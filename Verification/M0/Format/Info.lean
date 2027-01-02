import Verification.M0.Request
import M0.Runtime.Format.Info
import M0.Code.TableCursorImage
import M0.Code.TableDescriptorImage
import M0.Code.TableActivateImage

/-! The console ECALL, loop branches, return and remaining bytes of the
level string are checked against the original, loaded ELF. -/
namespace M0.Artifact
open MachCSL M0.Runtime M0.Mapped M0.Runtime.Format

set_option maxRecDepth 65536
set_option maxHeartbeats 6400000

theorem pool_symbols : image.checkSymbols KA.poolBindings = true := by decide +kernel
theorem pool_global_symbols : image.checkSymbols KA.poolGlobalBindings = true := by decide +kernel
theorem pool_return_symbols : image.checkSymbols KA.poolReturnBindings = true := by decide +kernel
theorem pool_balance_symbols : image.checkSymbols KA.poolBalanceBindings = true := by decide +kernel
theorem pool_finish_symbols : image.checkSymbols KA.poolFinishBindings = true := by decide +kernel
theorem pool_transfer_symbols : image.checkSymbols KA.poolTransferBindings = true := by decide +kernel
theorem table_symbols : image.checkSymbols KA.tableBindings = true := by decide +kernel
theorem table_guard_symbols : image.checkSymbols KA.tableGuardBindings = true := by decide +kernel
theorem table_loop_symbols : image.checkSymbols KA.tableLoopBindings = true := by decide +kernel
theorem table_cursor_symbols : image.checkSymbols KA.tableCursorBindings = true := by decide +kernel
theorem table_descriptor_symbols : image.checkSymbols KA.tableDescriptorBindings = true := by decide +kernel
theorem table_once_symbols : image.checkSymbols KA.tableOnceBindings = true := by decide +kernel
theorem table_activate_symbols : image.checkSymbols KA.tableActivateBindings = true := by decide +kernel
theorem table_map_symbols : image.checkSymbols KA.tableMapBindings = true := by decide +kernel
theorem table_entry_symbols : image.checkSymbols KA.tableEntryBindings = true := by decide +kernel
theorem table_down_symbols : image.checkSymbols KA.tableDownBindings = true := by decide +kernel

theorem service_instructions : codeOK image Console.reservedCode = true := by decide +kernel
theorem writer_instructions (xs : List (BitVec 8)) :
    codeOK image (WriteStr.writerLayout.rows xs) = true := by
  cases xs with
  | nil => decide +kernel
  | cons =>
    change codeOK image Console.writerCode = true
    have h := service_instructions
    rw [Console.reservedCode,codeOK_append,Bool.and_eq_true] at h
    exact h.1

theorem service_layout : image.codeLayout Console.reservedCode = true := by decide +kernel
theorem service_covered : (pcs Console.reservedCode).all (fun a =>
    decide (kernelWindow.contains a 4)) = true := by decide +kernel

theorem message : Console.Message image := by
  constructor <;> unfold Literal <;> constructor <;> kernel_rfl

theorem separator : Console.Separator image := by
  constructor <;> unfold Literal <;> constructor <;> kernel_rfl

theorem logTags : Console.Tags image := by
  constructor <;> unfold Literal <;> constructor <;> kernel_rfl

theorem messageBody : Console.Body image := by
  constructor
  · unfold Literal
    constructor <;> kernel_rfl
  · decide +kernel

theorem flagBytes : Console.FlagBytes image := by
  constructor <;> unfold Literal <;> constructor <;> kernel_rfl

theorem hexBytes : Console.HexBytes image := by
  unfold Console.HexBytes Literal
  decide +kernel

private theorem fresh_append {xs ys : Switch.Code} :
    Input.fresh (xs ++ ys) = true ↔ Input.fresh xs = true ∧ Input.fresh ys = true := by
  simp only [Input.fresh,pcs,List.map_append,List.all_append,Bool.and_eq_true]

/-- Check the unchanged pieces independently. Reducing one giant test
retains a quadratic number of conservative fetch-window comparisons. -/
private theorem borrow_fresh : Input.fresh Console.borrowCode = true := by decide +kernel
private theorem classify_fresh : Input.fresh Metadata.Mark.Loop.fullRows = true := by decide +kernel
private theorem submit_fresh : Input.fresh FrameAllocator.FirstLog.rows = true := by decide +kernel
private theorem inventory_fresh : Input.fresh Console.inventoryCode = true := by
  simp only [Console.inventoryCode,fresh_append,classify_fresh,submit_fresh,and_true]
  refine ⟨?_,?_,⟨?_,?_⟩,?_⟩
  all_goals decide +kernel
private theorem allocator_fresh : Input.fresh Console.allocatorCode = true := by decide +kernel

private theorem insertion_fresh : Input.fresh Console.insertionCode = true := by decide +kernel

private theorem kspace_fresh : Input.fresh Console.kspaceCode = true := by
  simp only [Console.kspaceCode,fresh_append]
  repeat' apply And.intro
  all_goals decide +kernel

theorem service_fresh : Input.fresh Console.reservedCode = true := by
  simp only [Console.reservedCode,fresh_append,borrow_fresh,inventory_fresh,allocator_fresh,
    insertion_fresh,kspace_fresh,true_and,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

theorem consoleCode [Board] [BootWindow] : Console.Linked image :=
  ⟨FileChecks.BootFile.output,⟨service_instructions,moveCode service_layout service_covered,
    service_fresh,by decide +kernel,service_covered⟩,message,separator,logTags,messageBody,flagBytes,hexBytes,
    by constructor <;> unfold Literal <;> constructor <;> kernel_rfl⟩

end M0.Artifact
