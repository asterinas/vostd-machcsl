import M0.Code.TableActivateImage
import M0.Runtime.Kspace.Record.Code
import M0.Runtime.Kspace.Table.Boot.KernelStart.Code

/-! Return to ostd::init and enter activate_kernel_page_table. The
reference count AMO is the first instruction after this prefix. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelResume
open MachCSL M0.Early

def retPC := rv_pc% KA.initKernelTable [543]
def ret := rv_sites% KA.tableKernelSnapshot [retPC,rv_pc% KA.initKernelTable [544]]
def entry := Kspace.Record.returnPC
def backPC := rv_pc% KA.ostdInit [79]
def probePC := rv_pc% KA.activateKernelTable [2]
def readPC := rv_pc% KA.activateKernelTable [8]
def refPC := rv_pc% KA.activateKernelTable [11]

def call := rv_sites% KA.tableActivateSnapshot [entry,backPC]
def save := rv_sites% KA.tableActivateSnapshot [KA.activateKernelTable,probePC]
def probe := rv_sites% KA.tableActivateSnapshot [probePC,readPC]
def load := rv_sites% KA.tableActivateSnapshot [readPC,refPC]
def sites := call ++ save ++ probe ++ load
def rows := code sites


end M0.Runtime.Kspace.Table.Boot.KernelResume
