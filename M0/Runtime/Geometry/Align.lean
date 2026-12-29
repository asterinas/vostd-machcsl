import M0.Code.Advance
import M0.Runtime.Geometry.AlignStep

/-! Machine execution for the first pass of region normalization.
The three recorded ranges retain their tags, and the largest exclusive
end is the end of RAM for every valid region layout. -/

namespace M0.Runtime.Geometry.Alignment
open MachCSL M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Align M0.Runtime.Geometry.Conditions
open M0.Runtime.Geometry.Normalize
open LeanRV64D hiding word
open private M0.Runtime.Geometry.Normalize.pageUp_eq from M0.Runtime.Geometry.Merge
open private M0.Runtime.Geometry.Alignment.page from M0.Runtime.Geometry.AlignStep

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

def initial : List (Reg × Addr) := [(1,(rv_next% entry [370])),(2,frameSP),(10,Collect.output),(11,destination)]
def frame (xs : Bytes) : Span := ⟨phys bound,0x60,xs⟩
def counter (xs : Bytes) : Span := ⟨M0.Regions.Search.gapPA,0xf0,xs⟩
def memory (dst save gap : Bytes) := work dst [frame save,counter gap]

def prologue := normalizeRegions_at0 ++ normalizeRegions_at20
def scan :=
  let compare := normalizeRegions_at99 ++ normalizeRegions_at97
  normalizeRegions_at67 ++ normalizeRegions_at70 ++ normalizeRegions_at71 ++
  normalizeRegions_at82 ++ compare ++ compare ++ normalizeRegions_at105

private theorem parts : Align.program =
    prologue ++ (Kind.ram.body ++ (Kind.image.body ++ (Kind.dtb.body ++ scan))) := by kernel_rfl

def begun (ds gap : Bytes) (s : Early.State) : Prop :=
  if Reserved.known s.regs (live 0) then
    match s.mem with
    | [a,f,g] =>
      if checkWord f.base (phys bound) && f.len == 0x60 &&
        checkWord (read f.bytes 0x40 8) (rv_next% entry [370]) then
        a = input ds ∧ g = counter gap
      else False
    | _ => False
  else False

private theorem doPrologue (r : RegMap) (ds save gap : Bytes) :
    let g := write gap 0 8 3
    obligations (fun _ => false) (rv_next% base [33]) (begun ds g) base
      ⟨Reserved.update r initial,memory ds save g⟩ prologue =
      (input ds = input ds ∧ counter g = counter g) := by
  dsimp only
  kernel_rfl

private theorem enter (r : RegMap) (ds save gap : Bytes)
    (reg : Reserved.known r initial = true) (count : read gap 0 8 = 3) :
    ∃ t, Early.run base ⟨r,memory ds save gap⟩ prologue = some ((rv_next% base [33]),t) ∧
      ∃ f, Loop 0 (memory ds f gap) t ∧ read f 0x40 8 = (rv_next% entry [370]) := by
  have h := doPrologue r ds save gap
  dsimp only at h
  rw [Reserved.update_eq _ _ reg,Dram.unchanged _ count] at h
  obtain ⟨t,ht,hp⟩ := Conditions.sound (Eq.mpr h ⟨rfl,rfl⟩)
  unfold begun at hp
  split at hp
  case isFalse => contradiction
  rename_i hr
  split at hp
  case h_2 => contradiction
  rename_i a f g eq
  split at hp
  case isFalse => contradiction
  rename_i check
  simp only [Bool.and_eq_true,checkWord_eq,beq_iff_eq] at check
  obtain ⟨⟨hl,hn⟩,ha⟩ := check
  have hf : frame f.bytes = f := by
    cases f
    dsimp only at hl hn
    subst_vars
    rfl
  exact ⟨t,ht,f.bytes,by rw [Loop,ite_eq_left hr,eq,hp.1,hp.2,memory,hf]; rfl,ha⟩

def finished : List (Reg × Addr) := [(2,sp),(8,Collect.output),(9,destination),(10,buf),
  (11,bound),(20,0x48),(21,0)]

def Scanned (endWord : Addr) (ds save : Bytes) (s : Early.State) : Prop :=
  if Reserved.known s.regs finished then
    s.regs.get 18 = endWord ∧ s.mem.take 2 = [input ds,frame save]
  else False

def stop (xs : Bytes) (j : Nat) :=
  applyWord (· + ·) (loadAt xs j) (loadAt xs (j+8))

private theorem doScan (r : RegMap) (ds save gap : Bytes) (z : Addr) :
    obligations (fun pc => pc == (rv_next% base [102])) (rv_next% base [114]) (Scanned z ds save)
      (rv_next% base [67]) ⟨Reserved.update r (live 3),memory ds save gap⟩ scan =
      (bcond .BLTU (stop ds 24) (stop ds 0) = true ∧
        bcond .BLTU (stop ds 48) (stop ds 0) = true ∧
        stop ds 0 = z ∧ [input ds,frame save] = [input ds,frame save]) := by
  kernel_rfl

private theorem loadedStop (xs : Bytes) (j : Nat) (p : Region) (hj : j ∈ [0,24,48])
    (h : p.atOffset xs j) : stop xs j = p.start + p.size := by
  have off {k : Nat} (h : k ∈ [0,8,24,32,48,56]) :
      loadAt xs k = read xs k 8 := by
    have e : (input xs).offset (physical (destination + word k)) = k := by
      change (input (fun _ => 0)).offset (physical (destination + word k)) = k
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h | h | h | h | h <;> subst k <;> decide +kernel
    unfold loadAt Load.extend Span.read
    rw [e]
    rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rw [stop,applyWord_eq,off (by simp; omega), off (by simp; omega),h.1,h.2.1]

private theorem blobSize {b : BootConfig} (v : (layoutFor b).Valid) :
    pageUp b.blobBytes = word (RegionLayout.pageBytes b.dtbBytes) := by
  have h : b.dtbStart + RegionLayout.pageBytes b.dtbBytes < 2^64 := Nat.lt_trans v.after v.top
  unfold RegionLayout.pageBytes at h
  exact M0.Runtime.Geometry.Normalize.pageUp_eq _ (by omega)

private theorem imageSize : pageUp kernelBytes = word (RegionLayout.pageBytes kernelBytes.toNat) := by
  decide +kernel

private theorem branch {x y : Nat} (h : x < y) (top : y < 2^64) :
    bcond .BLTU (word x) (word y) = true := by
  rw [bcond,BitVec.ult_iff_toNat_lt,word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

private theorem finish {b : BootConfig} (v : (layoutFor b).Valid) (ds save gap : Bytes)
    (h : records ds (pageUp kernelBytes) (pageUp b.blobBytes) b) {s : Early.State}
    (hs : Loop 3 (memory ds save gap) s) :
    ∃ t, Early.run (rv_next% base [67]) s scan = some ((rv_next% base [114]),t) ∧
      Scanned b.limit ds save t := by
  obtain ⟨r,m⟩ := s
  unfold Loop at hs
  split at hs
  case isFalse => contradiction
  rename_i reg
  dsimp only at reg hs
  subst m
  have test := doScan r ds save gap b.limit
  rw [Reserved.update_eq _ _ reg] at test
  apply Conditions.sound
  rw [test,loadedStop _ _ _ (by decide) h.1, loadedStop _ _ _ (by decide) h.2.1,
    loadedStop _ _ _ (by decide) h.2.2]
  simp only [ramFor,kernel,blobFor,imageSize,blobSize v,BootConfig.dtb,
    BootConfig.bytes,BootConfig.base,word, ← BitVec.ofNat_add]
  have k : KA.linked.physBase + word (RegionLayout.pageBytes kernelBytes.toNat) =
      word imageEnd := by decide +kernel
  rw [word] at k
  rw [k]
  exact ⟨branch (Nat.lt_trans v.gap (Nat.lt_trans v.blob v.after)) v.top, branch v.after v.top,rfl,trivial⟩

def first (b : BootConfig) (ds : Bytes) := storeRow .ram b.ram.base b.ram.size ds
def second (b : BootConfig) (ds : Bytes) := storeRow .image imageStart kernelBytes.toNat (first b ds)
def third (b : BootConfig) (ds : Bytes) := storeRow .dtb b.dtbStart b.dtbBytes (second b ds)

private theorem inputs {b : BootConfig} {ds : Bytes} (h : records ds kernelBytes b.blobBytes b) :
    (Kind.ram.row b.ram.base b.ram.size).atOffset ds 0 ∧
    (Kind.image.row imageStart kernelBytes.toNat).atOffset (first b ds) 24 ∧
    (Kind.dtb.row b.dtbStart b.dtbBytes).atOffset (second b ds) 48 := by
  have e : (Kind.image.row imageStart kernelBytes.toNat).atOffset (first b ds) 24 =
    (kernel kernelBytes).atOffset ds 24 := by kernel_rfl
  have f : (Kind.dtb.row b.dtbStart b.dtbBytes).atOffset (second b ds) 48 =
    (blobFor b b.blobBytes).atOffset ds 48 := by kernel_rfl
  rw [e,f]
  exact h

private theorem sizePage {b : BootConfig} (v : (layoutFor b).Valid) : b.ram.size % 4096 = 0 := by
  have a : b.ram.base % 4096 = 0 := v.basePage
  have z : (b.ram.base + b.ram.size) % 4096 = 0 := v.topPage
  omega

private theorem outputs {b : BootConfig} (v : (layoutFor b).Valid) (ds : Bytes) :
    records (third b ds) (pageUp kernelBytes) (pageUp b.blobBytes) b := by
  rw [blobSize v,imageSize]
  have e : (ramFor b) = (Kind.ram.row b.ram.base (RegionLayout.pageBytes b.ram.size)) := by
    rw [M0.Runtime.Geometry.Alignment.page (sizePage v)]
    rfl
  unfold records
  rw [e]
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals try apply Eq.trans _ (pack_eq _)
  all_goals kernel_rfl

theorem execute {b : BootConfig} (v : (layoutFor b).Valid) (r : RegMap) (ds save gap : Bytes)
    (hr : Reserved.known r initial = true) (hg : read gap 0 8 = 3)
    (hd : records ds kernelBytes b.blobBytes b) :
    ∃ t, Early.run base ⟨r,memory ds save gap⟩ Align.program = some ((rv_next% base [114]),t) ∧
      ∃ dst f, Scanned b.limit dst f t ∧ read f 0x40 8 = (rv_next% entry [370]) ∧
        records dst (pageUp kernelBytes) (pageUp b.blobBytes) b := by
  have hram : b.ram.base < b.ram.base + b.ram.size :=
    Nat.lt_trans v.before (Nat.lt_trans v.kernel (Nat.lt_trans v.gap (Nat.lt_trans v.blob v.after)))
  have hdtb : b.dtbStart < b.dtbStart + RegionLayout.pageBytes b.dtbBytes := v.blob
  have hp : 0 < b.dtbBytes := by unfold RegionLayout.pageBytes at hdtb; omega
  have top : b.ram.base + RegionLayout.pageBytes b.ram.size < 2^64 := by
    rw [M0.Runtime.Geometry.Alignment.page (sizePage v)]
    exact v.top
  obtain ⟨hramIn,himgIn,hdtIn⟩ := inputs hd
  rw [parts]
  obtain ⟨s,h,f,hs,ha⟩ := enter r ds save gap hr hg
  refine chain h ?_
  obtain ⟨t,ht,kt⟩ := iteration .ram ds [frame f,counter gap] b.ram.base b.ram.size
    hs hramIn v.basePage (by omega) top (fun _ => sizePage v)
  refine chain ht ?_
  obtain ⟨u,hu,ku⟩ := iteration .image (first b ds) [frame f,counter gap] imageStart kernelBytes.toNat
    kt himgIn v.startPage (by decide +kernel) (by decide +kernel) (by intro h; contradiction)
  refine chain hu ?_
  obtain ⟨w,hw,kw⟩ := iteration .dtb (second b ds) [frame f,counter gap] b.dtbStart b.dtbBytes
    ku hdtIn v.dtbPage hp (Nat.lt_trans v.after v.top) (by intro h; contradiction)
  refine chain hw ?_
  have last := outputs v ds
  obtain ⟨z,hz,kz⟩ := finish v (third b ds) f gap last kw
  exact ⟨z,hz,_,f,kz,ha,last⟩

end M0.Runtime.Geometry.Alignment
