import Verification.M0.Regression.Bytes

/-! Independently encoded DTBs with relocated tables, a configurable
peripheral depth, and optional root cell counts, CPU siblings and boot arguments. -/
namespace M0.Regression.Independent
open MachCSL M0.Runtime

private def zeros (n : Nat) := ByteArray.mk (Array.replicate n 0)
private def cstr (s : String) := s.toUTF8.push 0

private def prop (keys : List String) (name : String) (value : ByteArray) :=
  let off := (keys.takeWhile (· != name)).foldl (fun n k => n + k.utf8ByteSize + 1) 0
  word 3 ++ word value.size ++ word off ++ value ++ zeros (Fdt.align4 value.size - value.size)

structure Labels where
  driver : String := "driver"
  sibling : String := "bus"
  controller : String := "thermal-control@1000"

def encode (depth : Nat) (defaults : Bool) (args : Option String) (siblings : List Nat := [])
    (memoryFirst := false) (start := 80) (labels : Labels := {}) : ByteArray :=
  let keys := [labels.driver,"#size-cells","#address-cells","timebase-frequency","reg",
    "riscv,isa","mmu-type","device_type"] ++ (if args.isSome then ["bootargs"] else [])
  let names := keys.foldl (fun xs k => xs ++ cstr k) ByteArray.empty
  let field := prop keys
  let cells (a s : Nat) := field "#size-cells" (word s) ++ field "#address-cells" (word a)
  let serial := (List.range depth).foldl (fun child _ => nodeBytes "bus" child)
    (nodeBytes "serial@3000" ByteArray.empty)
  let extra := nodeBytes "arbitrary-peripheral-tree"
    (field labels.driver (cstr "foo") ++ serial)
  let isa := "rv64imafdch_zicbom_zicboz_zicntr_zicsr_zifencei_zihintntl_zihintpause_" ++
    "zihpm_zawrs_zfa_zca_zcd_zba_zbb_zbc_zbs_sstc_svadu"
  let cpu (name : String) (id : Nat) := nodeBytes name (field "reg" (word id) ++
    field "riscv,isa" (cstr isa) ++ field "mmu-type" (cstr "riscv,sv48") ++
    field "device_type" (cstr "cpu"))
  let records := siblings.foldl (fun acc id => acc ++ cpu s!"cpu@{id}" id) ByteArray.empty
  let cpus := nodeBytes "cpus" (cells 1 0 ++ field "timebase-frequency" (word 10000000) ++
    records ++ nodeBytes labels.sibling ByteArray.empty ++ cpu "cpu@0000000000000000" 0 ++
    nodeBytes labels.controller ByteArray.empty ++ word 4 ++ word 4)
  let ram := nodeBytes "memory@80000000"
    (field "reg" (word 0 ++ word 0x80000000 ++ (if defaults then ByteArray.empty else word 0) ++ word 0x08000000) ++
      field "device_type" (cstr "memory"))
  let subtrees := if memoryFirst then ram ++ extra ++ cpus else extra ++ cpus ++ ram
  let tree := word 4 ++ nodeBytes "" ((if defaults then ByteArray.empty else cells 2 2) ++ subtrees ++
    nodeBytes "chosen" ((args.map (fun text => field "bootargs" (cstr text))).getD ByteArray.empty)) ++ word 9
  let strings := start + tree.size + 20
  let size := strings + names.size + 16
  let header := [0xd00dfeed,size,start,strings,40,17,16,0,names.size,tree.size]
  header.foldl (fun xs v => xs ++ word v) ByteArray.empty ++
    zeros (start-40) ++ tree ++ zeros 20 ++ names ++ zeros 16

end M0.Regression.Independent
