import M0.Runtime.Reloc.Pattern.Sweep
import M0.Runtime.Reloc.Pattern.Topology
import M0.Runtime.Reloc.Family.Checks

/-! Predict the three DTB searches from node widths. The predictions
are lengths only. The guarded program must also reach the specified
postconditions. No intermediate machine state is an input. -/
namespace M0.Runtime.Reloc.Family.Queries
open MachCSL Pattern.Sweep

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- A pass visits each CPU and each core. CPU nodes occupy 400 bytes.
The topology scan has its own termination and width checks. -/
structure Names where
  cpus : List Pattern.Form
  cores : List Pattern.Form

/-- Relative cursors for the root lookup pattern. The lookup proof
checks the resulting offsets against both compiled iterator outputs. -/
def firstChild (dt : File) := 624 - Fdt.word dt 8
def parent (dt : File) := 576 - Fdt.word dt 8

def names (dt : File) : Option Names := do
  let tree ← Fdt.parse dt
  let cpus ← (tree.children.filter (·.named "cpu")).mapM
    (fun node => Pattern.Form.ofLength node.name.length)
  let cores := Pattern.Topology.plan dt ⟨parent dt,firstChild dt+400*cpus.length,0,7,0⟩
  guard (!cpus.isEmpty && !cores.isEmpty)
  return ⟨cpus,cores⟩

/-- Bound reduction work per proof, without limiting the number of
nodes. Each later batch starts after four ordinary link blocks. -/
def batches (k : Kind) (xs : List Pattern.Form) : List Nat :=
  match xs with
  | [] => []
  | v::vs =>
    let group := (v::vs).take batchSize
    let tail := (v::vs).drop batchSize
    let n := (group.map (fun f => blocks k f + 4)).sum - 4
    n :: (if tail.isEmpty then [] else 4 :: batches k tail)
termination_by xs.length
decreasing_by simp [batchSize]; omega

def ordinary (n : Nat) : List Nat :=
  List.replicate (n / 1200) 1200 ++ if n % 1200 = 0 then [] else [n % 1200]

/-- Four blocks enter cpu-map. The next 110 enter its first core. -/
def pass (x : Names) := batches .cpu x.cpus ++ [114] ++ batches .core x.cores

inductive Search where
  | arguments | reservations | initramfs

/-- Counts between the shared loops for this linked binary. In the
absence of a supported layout even a successful empty replay must
not count as reaching a return. -/
def path (x : Names) : Search → List Nat
  | .arguments =>
    ordinary 2579 ++ pass x ++ ordinary 4100 ++ pass x ++ ordinary 1514
  | .reservations =>
    ordinary 2763 ++ pass x ++ ordinary 10579 ++ pass x ++ ordinary 7830
  | .initramfs =>
    ordinary 2583 ++ pass x ++ ordinary 1514

def schedule (dt : File) (s : Search) := ((names dt).map (path · s)).getD []

section
variable [w : Stack.Window]

def replay (pick : Cut → SiteProof w) (dt : File) (d : Data) : Cut → List Nat → Option Cut
  | c, [] => Family.advance (scanMask dt) d c 0
  | c, n::ns => (Pattern.Sweep.advance pick dt (scanMask dt) d c n).bind
      (fun q => replay pick dt d q ns)

def reached (pick : Cut → SiteProof w) (dt : File) (d : Data)
    (c : Cut) (ns : List Nat) (post : Cut → Bool) :=
  !ns.isEmpty && (replay pick dt d c ns).any post

variable {dt : File} {d : Data} {c : Cut} {ns : List Nat} {pick : Cut → SiteProof w}
    {post : Cut → Bool}

theorem trace (ok : reached pick dt d c ns post = true) :
    Trace (scanMask dt) d (fun t => post t = true) c ns.sum := by
  have hit := (Bool.and_eq_true_iff.mp ok).2
  clear ok
  induction ns generalizing c with
  | nil =>
    rw [replay] at hit
    cases step : Family.advance (scanMask dt) d c 0 with
    | none => rw [step] at hit; contradiction
    | some t =>
      rw [step] at hit
      refine ⟨[(0,t)],rfl,Family.push step ⟨?_,hit⟩⟩
      obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp step
      unfold Family.advance
      rw [Cut.thaw]
      rfl
  | cons n ns ih =>
    rw [replay,advance_eq] at hit
    cases step : Family.advance (scanMask dt) d c n with
    | none => rw [step] at hit; contradiction
    | some t =>
      rw [step,Option.bind_some] at hit
      obtain ⟨xs,len,tail⟩ := ih hit
      exact ⟨(n,t)::xs,by simp only [List.map_cons,List.sum_cons,len],Family.push step tail⟩

/-- Optional proof splitting for large reductions. Local cuts never
occur in the result and their lengths must equal the file schedule. -/
theorem reduce {steps : List (Nat × Cut)}
    (nonempty : ns.isEmpty = false)
    (sizes : ns = steps.map Prod.fst)
    (hits : Family.checked (scanMask dt) d (fun t => post t = true) c steps) :
    reached pick dt d c ns post = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by simp [nonempty],?_⟩
  rw [sizes]
  clear nonempty sizes
  induction steps generalizing c with
  | nil =>
    rw [checked] at hits
    rw [List.map_nil,replay,hits.1]
    exact hits.2
  | cons nt steps ih =>
    obtain ⟨n,t⟩ := nt
    rw [checked] at hits
    rw [List.map_cons,replay,advance_eq,hits.1,Option.bind_some]
    exact ih hits.2

end

def arguments (img : Image) (dt : File) :=
  reached shallow dt (Args.data img dt) (Args.start dt) (schedule dt .arguments)
    (fun t => decide (Args.Final t))

def reservations (img : Image) (dt : File) :=
  @reached Stack.Window.deep deep dt (Discover.data img dt) (Reserve.start dt) (schedule dt .reservations) Reserve.empty

def initramfs (img : Image) (dt : File) :=
  @reached Stack.Window.deep deep dt (Reserve.initData img dt) Reserve.initStart (schedule dt .initramfs) Reserve.noInitrd

theorem args_ok {img : Image} {dt : File} (ok : arguments img dt = true) :
    Trace (scanMask dt) (Args.data img dt) Args.Final (Args.start dt) (schedule dt .arguments).sum := by
  have run := trace ok
  simpa only [decide_eq_true_eq] using run

theorem tables_ok {img : Image} {dt : File} (room : (Reserve.off dt).toNat < dt.size)
    (r : reservations img dt = true) (i : initramfs img dt = true) :
    Family.reservations img dt (schedule dt .reservations).sum (schedule dt .initramfs).sum :=
  ⟨room,trace (w := Stack.Window.deep) r,trace (w := Stack.Window.deep) i⟩

end M0.Runtime.Reloc.Family.Queries
