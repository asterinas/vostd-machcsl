import M0.Runtime.Kspace.Table.DirectMap.Code

/-! The three mapping loops share a page selector. Each caller supplies its
own instruction sites, register assignment and page permissions. -/
namespace M0.Runtime.Kspace.Table.DirectMap
open MachCSL M0.Early

abbrev Mapper := Cursor.Copy.Call

namespace Mapper

def attributes : Mapper → BitVec 16
  | .linear | .descriptors => 0x304
  | .kernel => 0x704

def len : Mapper → BitVec 5
  | .linear => 19
  | .descriptors | .kernel => 9

def virt : Mapper → BitVec 5
  | .linear => 20
  | .descriptors | .kernel => 18

def step : Mapper → BitVec 5
  | .linear => 21
  | .descriptors | .kernel => 19

def flags : Mapper → BitVec 5
  | .linear => 22
  | .descriptors | .kernel => 20

def kind : Mapper → BitVec 5
  | .linear => 23
  | .descriptors | .kernel => 21

def present : Mapper → BitVec 5
  | .linear => 24
  | .descriptors | .kernel => 22

def ahead : Mapper → BitVec 5
  | .linear => 25
  | .descriptors | .kernel => 23

def advancePC : Mapper → PAddr
  | .linear => DirectMap.advancePC
  | .descriptors => rv_pc% KA.initKernelTable [253]
  | .kernel => rv_pc% KA.initKernelTable [415]

def putPC : Mapper → PAddr
  | .linear => DirectMap.putPC
  | .descriptors => rv_pc% KA.initKernelTable [256]
  | .kernel => rv_pc% KA.initKernelTable [418]

def passPC : Mapper → PAddr
  | .linear => DirectMap.passPC
  | .descriptors => rv_pc% KA.initKernelTable [261]
  | .kernel => rv_pc% KA.initKernelTable [423]

def callPC : Mapper → PAddr
  | .linear => DirectMap.callPC
  | .descriptors => rv_pc% KA.initKernelTable [263]
  | .kernel => rv_pc% KA.initKernelTable [425]

def returnPC : Mapper → PAddr
  | .linear => DirectMap.returnPC
  | .descriptors => rv_pc% KA.initKernelTable [265]
  | .kernel => rv_pc% KA.initKernelTable [427]

def choosePC : Mapper → PAddr
  | .linear => DirectMap.choosePC
  | .descriptors => rv_pc% KA.initKernelTable [267]
  | .kernel => rv_pc% KA.initKernelTable [429]

def lessPC : Mapper → PAddr
  | .linear => DirectMap.lessPC
  | .descriptors => rv_pc% KA.initKernelTable [271]
  | .kernel => rv_pc% KA.initKernelTable [433]

def levelPC : Mapper → PAddr
  | .linear => DirectMap.levelPC
  | .descriptors => rv_pc% KA.initKernelTable [272]
  | .kernel => rv_pc% KA.initKernelTable [434]

def shiftPC : Mapper → PAddr
  | .linear => DirectMap.shiftPC
  | .descriptors => rv_pc% KA.initKernelTable [276]
  | .kernel => rv_pc% KA.initKernelTable [438]

def comparePC : Mapper → PAddr
  | .linear => DirectMap.comparePC
  | .descriptors => rv_pc% KA.initKernelTable [277]
  | .kernel => rv_pc% KA.initKernelTable [439]

def alignPC : Mapper → PAddr
  | .linear => DirectMap.alignPC
  | .descriptors => rv_pc% KA.initKernelTable [282]
  | .kernel => rv_pc% KA.initKernelTable [444]

def donePC : Mapper → PAddr
  | .linear => DirectMap.donePC
  | .descriptors => rv_pc% KA.initKernelTable [286]
  | .kernel => rv_pc% KA.initKernelTable [448]

def wrapPC : Mapper → PAddr
  | .linear => DirectMap.wrapPC
  | .descriptors => rv_pc% KA.initKernelTable [287]
  | .kernel => rv_pc% KA.initKernelTable [449]

def choose : Mapper → List Site
  | .linear => DirectMap.choose
  | .descriptors => rv_sites% KA.tableDescriptorSnapshot [choosePC .descriptors,lessPC .descriptors]
  | .kernel => rv_sites% KA.tableKernelSnapshot [choosePC .kernel,lessPC .kernel]

def less : Mapper → List Site
  | .linear => DirectMap.less
  | .descriptors => rv_sites% KA.tableDescriptorSnapshot [lessPC .descriptors,levelPC .descriptors]
  | .kernel => rv_sites% KA.tableKernelSnapshot [lessPC .kernel,levelPC .kernel]

def level : Mapper → List Site
  | .linear => DirectMap.level
  | .descriptors => rv_sites% KA.tableDescriptorSnapshot [levelPC .descriptors,shiftPC .descriptors]
  | .kernel => rv_sites% KA.tableKernelSnapshot [levelPC .kernel,shiftPC .kernel]

def compareSize : Mapper → List Site
  | .linear => DirectMap.compareSize
  | .descriptors => rv_sites% KA.tableDescriptorSnapshot [comparePC .descriptors,alignPC .descriptors]
  | .kernel => rv_sites% KA.tableKernelSnapshot [comparePC .kernel,alignPC .kernel]

def align : Mapper → List Site
  | .linear => DirectMap.align
  | .descriptors => rv_sites% KA.tableDescriptorSnapshot [alignPC .descriptors,donePC .descriptors]
  | .kernel => rv_sites% KA.tableKernelSnapshot [alignPC .kernel,donePC .kernel]

def advance : Mapper → List Site
  | .linear => DirectMap.advance
  | .descriptors => rv_sites% KA.tableDescriptorSnapshot [advancePC .descriptors,putPC .descriptors]
  | .kernel => rv_sites% KA.tableKernelSnapshot [advancePC .kernel,putPC .kernel]

def putArgs : Mapper → List Site
  | .linear => DirectMap.putArgs
  | .descriptors => rv_sites% KA.tableDescriptorSnapshot [putPC .descriptors,passPC .descriptors]
  | .kernel => rv_sites% KA.tableKernelSnapshot [putPC .kernel,passPC .kernel]

def pass : Mapper → List Site
  | .linear => DirectMap.pass
  | .descriptors => rv_sites% KA.tableDescriptorSnapshot [passPC .descriptors,returnPC .descriptors]
  | .kernel => rv_sites% KA.tableKernelSnapshot [passPC .kernel,returnPC .kernel]

def shift : Mapper → Binary.Row
  | .linear => DirectMap.shift
  | .descriptors => rv_row% KA.tableDescriptorSnapshot [shiftPC .descriptors]
  | .kernel => rv_row% KA.tableKernelSnapshot [shiftPC .kernel]

def invoke (c : Mapper) := (advance c ++ putArgs c) ++ pass c
def probe (c : Mapper) := (code (level c) ++ [(shiftPC c,shift c)]) ++ code (compareSize c)
def selectRows (c : Mapper) := (code (choose c) ++ (probe c ++ code (less c))) ++ code (align c)
def requestRows (c : Mapper) := selectRows c ++ code (invoke c)

theorem size (c : Mapper) :
    (requestRows c).length = 31 ∧ ((requestRows c).map Prod.fst).Nodup := by cases c <;> decide +kernel

end Mapper
end M0.Runtime.Kspace.Table.DirectMap
