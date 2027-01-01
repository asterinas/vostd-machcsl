import M0.Runtime.Kspace.Table.DirectMap.Mapper

/-! The loop test shares the selector and call sites with the first iteration. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Loop
open MachCSL M0.Early

def finishedPC := rv_pc% KA.initKernelTable [159]
def test := rv_sites% KA.tableMapSnapshot [returnPC,choosePC]
def rows := code test ++ (selectRows ++ code invoke)
def targetPC (n : PAddr) := if n = 0 then finishedPC else exitPC

def finishedPCAt : Mapper → PAddr
  | .linear => finishedPC
  | .descriptors => rv_pc% KA.initKernelTable [300]
  | .kernel => rv_pc% KA.initKernelTable [462]

def testAt : Mapper → List Site
  | .linear => test
  | .descriptors => rv_sites% KA.tableDescriptorSnapshot
    [Mapper.returnPC .descriptors,Mapper.choosePC .descriptors]
  | .kernel => rv_sites% KA.tableKernelSnapshot
    [Mapper.returnPC .kernel,Mapper.choosePC .kernel]

def rowsAt (c : Mapper) := code (testAt c) ++ Mapper.requestRows c
def targetPCAt (c : Mapper) (n : PAddr) := if n = 0 then finishedPCAt c else exitPC

theorem size (c : Mapper) :
    (rowsAt c).length = 33 ∧ ((rowsAt c).map Prod.fst).Nodup := by cases c <;> decide +kernel

end M0.Runtime.Kspace.Table.DirectMap.Loop
