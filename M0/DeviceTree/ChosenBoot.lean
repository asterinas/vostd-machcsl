import M0.DeviceTree.Find

/-! Both boot paths provide the same arguments and memory at the
entries of Fdt::chosen and find_node, independently of the firmware pointer encoding. -/

namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Mapped

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def chosenPoint (img : Image) : Checkpoint GF :=
  ⟨KA.chosen, i.chosenState k img⟩

theorem toChosen [BootWindow] (img : Image) (hc : ChosenCode img)
    (fits : img.fits i.config = true) :
    i.advances (GF := GF) k img (i.oncePoint k img) (i.chosenPoint k img) :=
  fun land hk => i.onceToChosen k land hk img hc fits

abbrev supervisorToChosen (img : Image) := i.supervisorTo k img (i.chosenPoint (GF := GF) k img)

theorem supervisorChosenWitness [Reset.StubWindow] (img : Image) (hc : ChosenCode img)
    (fits : img.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (mapped : pa.toNat + 40 ≤ 2^39) :
    i.supervisorToChosen (GF := GF) k img :=
  i.extendSupervisor k (i.supervisorOnceWitness k img hc.toOnceCode fits reserved mapped)
    (i.toChosen k img hc fits)

abbrev bootToChosen (a : Reset.Args) (img : Image) :=
  i.bootTo k a img (i.chosenPoint (GF := GF) k img)

theorem chosenWitness [Reset.StubWindow] (a : Reset.Args) (h : i.Stub k a)
    (img : Image) (hc : ChosenCode img) (fits : img.fits i.config = true) :
    i.bootToChosen (GF := GF) k a img :=
  i.extendReset k a h (i.onceWitness k a h img hc.toOnceCode fits) (i.toChosen k img hc fits)

def findPoint (img : Image) : Checkpoint GF :=
  ⟨KA.nodeFind, i.findState k img⟩

theorem toFind [BootWindow] (img : Image) (hc : FindCode img)
    (fits : img.fits i.config = true) :
    i.advances (GF := GF) k img (i.chosenPoint k img) (i.findPoint k img) :=
  fun land hk => i.chosenToFind k land hk img hc fits

abbrev supervisorToFind (img : Image) := i.supervisorTo k img (i.findPoint (GF := GF) k img)

theorem supervisorFindWitness [Reset.StubWindow] (img : Image) (hc : FindCode img)
    (fits : img.fits i.config = true)
    (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor)
    (mapped : pa.toNat + 40 ≤ 2^39) :
    i.supervisorToFind (GF := GF) k img :=
  i.extendSupervisor k (i.supervisorChosenWitness k img hc.toChosenCode fits reserved mapped)
    (i.toFind k img hc fits)

abbrev bootToFind (a : Reset.Args) (img : Image) :=
  i.bootTo k a img (i.findPoint (GF := GF) k img)

theorem findWitness [Reset.StubWindow] (a : Reset.Args) (h : i.Stub k a)
    (img : Image) (hc : FindCode img) (fits : img.fits i.config = true) :
    i.bootToFind (GF := GF) k a img :=
  i.extendReset k a h (i.chosenWitness k a h img hc.toChosenCode fits) (i.toFind k img hc fits)

end M0.Runtime.Input
