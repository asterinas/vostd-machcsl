import M0.Certificates.Family.PayloadResources
import M0.Certificates.Family.Choices.Route
import M0.Certificates.Family.Nodes

/-! Reuse a single selected path after edits to unobserved payloads.
The enabled and counted CPU sets can differ. The checks preserve every
property lookup, the classifier's aligned name reads and the terminal
iterator token. They do not require an editable status string. -/
namespace M0.Runtime.Reloc.Feature.Choices
open MachCSL LeanRV64D Family Allocation.Processors

set_option maxRecDepth 32768
set_option maxHeartbeats 3200000

theorem Same.statusAt {src dt : File} {i n : Nat} (h : Same dt src i n)
    (k : Nat) (lt : k ≤ n) :
    Reloc.statusAt dt i k = Reloc.statusAt src i k := by
  unfold Reloc.statusAt
  split
  · simp only [okay,h.size,h.head (by omega),h.eq 1 (by omega),h.eq 2 (by omega),h.eq 3 (by omega)]
  split
  · simp only [shortOkay,h.size,h.head (by omega),h.eq 1 (by omega)]
  rfl

def fixedText (img : Image) (src : File) (h : Mask) (j : Nat) (key : PAddr) (width : Nat) :=
  (findKey img src key width j (Fdt.word src 36 / 4)).all fun pos =>
    avoids h (Isa.dataPos src pos) (Node.Property.count src pos)

def fixedCpu (img : Image) (src : File) (h : Mask) (s : Child.Step) :=
  headers h src s.props (Fdt.word src 36 / 4) &&
    avoids h (s.name src) 4 &&
    fixedText img src h s.props Usable.statusKey 6 &&
    fixedText img src h s.props Usable.mmuKey 8 &&
    fixedText img src h s.props device 11

def fixedReads (img : Image) (src : File) (h : Mask) : List Child.Item → Nat → Bool
  | [], pos => Runtime.Iterator.endCheck src pos (fun i => avoids h (Fdt.word src 8 + i) 4)
  | x::xs, _ =>
    avoids h (Classify.base (x.step.name src)) (Classify.span (x.step.name src) x.step.length + 1) &&
    (match x.kind with
    | .topology => true
    | .cpu _ => fixedCpu img src h x.step) &&
    fixedReads img src h xs x.step.stop

namespace Stable
variable {img : Image} {src dt : File} {h : Mask} (a : Stable h src dt)
include a

theorem fixedCount {s : Child.Step} {enabled : Bool}
    (aligned : avoids h (Classify.base (s.name src)) (Classify.span (s.name src) s.length + 1) = true)
    (ok : fixedCpu img src h s = true) :
    countable img dt s enabled = countable img src s enabled := by
  simp only [fixedCpu,fixedText,Bool.and_eq_true,Option.all_eq_true] at ok
  obtain ⟨⟨⟨⟨hs,nm⟩,status⟩,mm⟩,dev⟩ := ok
  have name := a.name_eq (s := s) nm
  have st : status? img dt s.props = status? img src s.props :=
    a.inspect_eq hs Usable.statusKey 6 true (fun f i n => some (Reloc.statusAt f i n)) status
      fun i n read k hk => congrArg some (read.statusAt k hk)
  have m : mmu? img dt s.props = mmu? img src s.props :=
    a.inspect_eq hs Usable.mmuKey 8 false (mmuAt img) mm (fun _ _ read => read.mmu img)
  have d : device? img dt s.props = device? img src s.props :=
    a.inspect_eq hs device 11 false (deviceAt img) dev (fun _ _ read => read.kind img)
  have missing : absentKey img dt regName 3 s.props (Fdt.word dt 36 / 4) =
      absentKey img src regName 3 s.props (Fdt.word src 36 / 4) := by
    rw [absentKey,absentKey,a.hdr 36 (by decide),(a.seek img regName 3 _ _ hs).1]
  rw [countable,countable,name,a.name,
    Classify.check_eq a.size (fun j hj => a.holes aligned j (by omega))]
  simp only [acceptsCpu,rejectsCpu,ignoredCpu,st,m,d,missing,
    a.prop img regName 3 4 _ hs,a.prop img regName 3 8 _ hs]

theorem fixedItems {xs : List Child.Item} {parent expected pos n : Nat} {first : Bool}
    (clear : fixedReads img src h xs pos = true)
    (ok : Family.items img src parent expected xs first pos n = true) :
    Family.items img dt parent expected xs first pos n = true := by
  induction xs generalizing first pos n with
  | nil =>
    rw [Family.items,Bool.and_eq_true] at ok ⊢
    exact ⟨ok.1,a.terminal clear⟩
  | cons x xs ih =>
    obtain ⟨s,kind⟩ := x
    rw [fixedReads,Bool.and_eq_true,Bool.and_eq_true] at clear
    rw [Family.items,Bool.and_eq_true] at ok ⊢
    have eq : kind.matchesFile img dt first s = kind.matchesFile img src first s := by
      cases kind with
      | topology => exact a.topology clear.1.1
      | cpu enabled => exact a.fixedCount clear.1.1 clear.1.2
    exact ⟨by rw [← eq] at ok; exact ok.1,ih clear.2 ok.2⟩

end Stable
end M0.Runtime.Reloc.Feature.Choices

namespace M0.Runtime.Reloc.Family.Payloads
open MachCSL Feature.Choices

/-! When a certificate uses the selected path, changing an ID affects
the ordered ID list but cannot turn a missing reg property into a present
one. The status, type and MMU strings determine eligibility. -/

def eligibility (m : Mask) (node : Fdt.Node) :=
  !node.named "cpu" ||
    (m.fixed node "status" && m.fixed node "mmu-type" && m.fixed node "device_type")

private theorem eligible {src dt : File} {node : Fdt.Node} {m : Mask} (a : Agreement m src dt)
    (clear : eligibility m node = true) :
    (Fdt.hartId dt node).isSome = (Fdt.hartId src node).isSome := by
  cases cpu : node.named "cpu" with
  | false => rw [Fdt.hartId_nonCpu _ cpu,Fdt.hartId_nonCpu _ cpu]
  | true =>
    simp only [eligibility,cpu,Bool.not_true,Bool.false_or,Bool.and_eq_true] at clear
    obtain ⟨⟨status,mmu⟩,dev⟩ := clear
    have usable : Fdt.usableHart dt node = Fdt.usableHart src node := by
      rw [Fdt.usableHart,Fdt.usableHart,a.stringProp status,a.stringProp mmu]
    have reg : (Fdt.regId dt node).isSome = (Fdt.regId src node).isSome := by
      simp only [Fdt.regId,bind,Option.isSome_bind,pure,Option.isSome_some]
    simp only [Fdt.hartId,usable,a.stringProp dev,bind,Option.isSome_bind,reg]

private theorem sameCount {src dt : File} {m : Mask} (a : Agreement m src dt)
    {xs : List Fdt.Node} (ok : xs.all (eligibility m) = true) :
    (xs.filterMap (Fdt.hartId dt)).length = (xs.filterMap (Fdt.hartId src)).length := by
  induction xs with
  | nil => rfl
  | cons n ns ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    have eq := eligible a head
    rw [List.filterMap_cons,List.filterMap_cons]
    cases u : Fdt.hartId dt n <;> cases v : Fdt.hartId src n <;>
      simp [u,v,ih tail] at eq ⊢

structure Profile (img : Image) (src : File) (q : Child.Schedule) : Prop where
  parser : parserClear (scanMask src) src = true
  decoder : protects src = true
  census : (Fdt.parse src).any (fun t => t.children.all (eligibility (probeMask src))) = true
  names : (probeMask src).before (Fdt.word src 12)
  classifies : fixedReads img src (probeMask src) q.items q.start = true

namespace Profile
variable {img : Image} {src dt : File} {ms : Feature.Masks} {n : Nat} {q : Child.Schedule}

theorem resources (p : Profile img src q) (xs : List (Update src)) :
    Runtime.discover (patch src xs) = Runtime.discover src :=
  decode (intact xs) p.decoder rfl ((agreement xs true).parse p.parser)

theorem count (p : Profile img src q)
    (scan : Agreement (scanMask src) src dt) (probe : Agreement (probeMask src) src dt) :
    FromFile.harts dt = FromFile.harts src := by
  obtain ⟨tree,parsed,ok⟩ := (Option.any_eq_true _ _).mp p.census
  simp only [FromFile.harts,FromFile.route,FromFile.children_count,scan.parse p.parser,
    parsed,Option.map_some,Option.getD_some]
  exact sameCount probe ok

def transfer {c : Family.Certificate img src n ms} (p : Profile img src c.route.children)
    (scan : Agreement (scanMask src) src dt) (probe : Agreement (probeMask src) src dt) :
    Reloc.Certificate img dt n := by
  have fixed : Stable (probeMask src) src dt :=
    ⟨probe.size,probe.hdr,fun clear _ hj => probe.byte _ (Mask.sub (of_decide_eq_true clear) hj),p.names⟩
  exact c.rebuild scan (scan.offset p.parser) _ c.children
    (fixed.fixedItems p.classifies c.cpuFile) (c.probe_ok probe)

variable {c : Family.Certificate img src (FromFile.harts src) ms}

theorem reuse (p : Profile img src c.route.children)
    (scan : Agreement (scanMask src) src dt) (probe : Agreement (probeMask src) src dt) :
    Certifies img dt := by
  intro r read _
  rw [← FromFile.harts_eq read,p.count scan probe]
  exact ⟨p.transfer (c := c) scan probe⟩

theorem file (p : Profile img src c.route.children) (xs : List (Update src)) :
    Certifies img (patch src xs) :=
  p.reuse (c := c) (agreement xs true) (agreement xs false)

theorem configure (p : Profile img src c.route.children)
    (lo : 40 ≤ (bank src).start) (hi : finish src ≤ src.size) (ram : RamBank)
    (settings : List (Setting src)) (xs : List (Update src)) :
    Certifies img (patch (Setting.applyAll ram settings) xs) :=
  p.reuse (c := c) (editAgreement lo hi ram settings xs true)
    (editAgreement lo hi ram settings xs false)

end Profile
end M0.Runtime.Reloc.Family.Payloads
