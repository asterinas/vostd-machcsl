import M0.Code.TableCopyImage
import M0.Code.TableKernelImage
import M0.Code.TableDescriptorImage
import M0.Runtime.Kspace.Table.Cursor.Code

/-! Consume the result of Cursor::new in init_kernel_page_table. -/
namespace M0.Runtime.Kspace.Table.Cursor.Copy
open MachCSL M0.Early

inductive Call where
  | linear
  | descriptors
  | kernel

def exitPC := KA.memcpy

namespace Call

def tag : Call → BitVec 5
  | .linear => 20
  | .descriptors => 21
  | .kernel => 20

def entry : Call → PAddr
  | .linear => rv_pc% KA.initKernelTable [77]
  | .descriptors => rv_pc% KA.initKernelTable [215]
  | .kernel => rv_pc% KA.initKernelTable [379]

def savePC : Call → PAddr
  | .linear => rv_pc% KA.initKernelTable [82]
  | .descriptors => rv_pc% KA.initKernelTable [220]
  | .kernel => rv_pc% KA.initKernelTable [384]

def testPC : Call → PAddr
  | .linear => rv_pc% KA.initKernelTable [85]
  | .descriptors => rv_pc% KA.initKernelTable [223]
  | .kernel => rv_pc% KA.initKernelTable [387]

def argsPC : Call → PAddr
  | .linear => rv_pc% KA.initKernelTable [86]
  | .descriptors => rv_pc% KA.initKernelTable [224]
  | .kernel => rv_pc% KA.initKernelTable [388]

def callPC : Call → PAddr
  | .linear => rv_pc% KA.initKernelTable [89]
  | .descriptors => rv_pc% KA.initKernelTable [227]
  | .kernel => rv_pc% KA.initKernelTable [391]

def returnPC : Call → PAddr
  | .linear => rv_pc% KA.initKernelTable [91]
  | .descriptors => rv_pc% KA.initKernelTable [229]
  | .kernel => rv_pc% KA.initKernelTable [393]

def failure : Call → PAddr
  | .linear => rv_pc% KA.initKernelTable [576]
  | .descriptors => rv_pc% KA.initKernelTable [590]
  | .kernel => rv_pc% KA.initKernelTable [604]

def load : Call → List Site
  | .linear => rv_sites% KA.tableCopySnapshot [entry .linear,savePC .linear]
  | .descriptors => rv_sites% KA.tableDescriptorSnapshot [entry .descriptors,savePC .descriptors]
  | .kernel => rv_sites% KA.tableKernelSnapshot [entry .kernel,savePC .kernel]

def save : Call → List Site
  | .linear => rv_sites% KA.tableCopySnapshot [savePC .linear,testPC .linear]
  | .descriptors => rv_sites% KA.tableDescriptorSnapshot [savePC .descriptors,testPC .descriptors]
  | .kernel => rv_sites% KA.tableKernelSnapshot [savePC .kernel,testPC .kernel]

def test : Call → List Site
  | .linear => rv_sites% KA.tableCopySnapshot [testPC .linear,argsPC .linear]
  | .descriptors => rv_sites% KA.tableDescriptorSnapshot [testPC .descriptors,argsPC .descriptors]
  | .kernel => rv_sites% KA.tableKernelSnapshot [testPC .kernel,argsPC .kernel]

def args : Call → List Site
  | .linear => rv_sites% KA.tableCopySnapshot [argsPC .linear,returnPC .linear]
  | .descriptors => rv_sites% KA.tableDescriptorSnapshot [argsPC .descriptors,returnPC .descriptors]
  | .kernel => rv_sites% KA.tableKernelSnapshot [argsPC .kernel,returnPC .kernel]

def sites (c : Call) := ((c.load ++ c.save) ++ c.test) ++ c.args
def rows (c : Call) := code c.sites

theorem size (c : Call) : c.rows.length = 14 ∧ (c.rows.map Prod.fst).Nodup := by
  cases c <;> decide +kernel

end Call

def entry := Call.linear.entry
def returnPC := Call.linear.returnPC
def sites := Call.linear.sites
def rows := Call.linear.rows

theorem size : rows.length = 14 ∧ (rows.map Prod.fst).Nodup := Call.linear.size

end M0.Runtime.Kspace.Table.Cursor.Copy
