import Verification.M0.Regression.Bytes

/-! Independently encoded DTBs with relocated tables, a configurable
peripheral depth, and optional root cell counts and boot arguments. -/
namespace M0.Regression.Independent
open MachCSL M0.Runtime

private def zeros (n : Nat) := ByteArray.mk (Array.replicate n 0)
private def cstr (s : String) := s.toUTF8.push 0

private def prop (keys : List String) (name : String) (value : ByteArray) :=
  let off := (keys.takeWhile (· != name)).foldl (fun n k => n + k.utf8ByteSize + 1) 0
  word 3 ++ word value.size ++ word off ++ value ++ zeros (Fdt.align4 value.size - value.size)

def encode (depth : Nat) (defaults : Bool) (args : Option String) : ByteArray :=
  let keys := ["driver","#size-cells","#address-cells","timebase-frequency","reg",
    "riscv,isa","mmu-type","device_type"] ++ (if args.isSome then ["bootargs"] else [])
  let names := keys.foldl (fun xs k => xs ++ cstr k) ByteArray.empty
  let field := prop keys
  let cells (a s : Nat) := field "#size-cells" (word s) ++ field "#address-cells" (word a)
  let serial := (List.range depth).foldl (fun child _ => nodeBytes "bus" child)
    (nodeBytes "serial@3000" ByteArray.empty)
  let extra := nodeBytes "arbitrary-peripheral-tree"
    (field "driver" (cstr "foo") ++ serial)
  let isa := "rv64imafdch_zicbom_zicboz_zicntr_zicsr_zifencei_zihintntl_zihintpause_" ++
    "zihpm_zawrs_zfa_zca_zcd_zba_zbb_zbc_zbs_sstc_svadu"
  let cpu := nodeBytes "cpu@0000000000000000" (field "reg" (word 0) ++
    field "riscv,isa" (cstr isa) ++ field "mmu-type" (cstr "riscv,sv48") ++
    field "device_type" (cstr "cpu"))
  let cpus := nodeBytes "cpus" (cells 1 0 ++ field "timebase-frequency" (word 10000000) ++
    nodeBytes "bus" ByteArray.empty ++ cpu ++ nodeBytes "thermal-control@1000" ByteArray.empty ++ word 4 ++ word 4)
  let ram := nodeBytes "memory@80000000"
    (field "reg" (word 0 ++ word 0x80000000 ++ (if defaults then ByteArray.empty else word 0) ++ word 0x08000000) ++
      field "device_type" (cstr "memory"))
  let tree := word 4 ++ nodeBytes "" ((if defaults then ByteArray.empty else cells 2 2) ++ extra ++ cpus ++ ram ++
    nodeBytes "chosen" ((args.map (fun text => field "bootargs" (cstr text))).getD ByteArray.empty)) ++ word 9
  let start := 80
  let strings := start + tree.size + 20
  let size := strings + names.size + 16
  let header := [0xd00dfeed,size,start,strings,40,17,16,0,names.size,tree.size]
  header.foldl (fun xs v => xs ++ word v) ByteArray.empty ++
    zeros (start-40) ++ tree ++ zeros 20 ++ names ++ zeros 16

end M0.Regression.Independent
