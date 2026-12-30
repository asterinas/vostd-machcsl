import M0.Runtime.Metadata.Borrow.Encode.Physical

/-! The pages allocated by the early cursors satisfy the physical
address constraints used by the shared pointer encoder. -/
namespace M0.Runtime.Metadata.Borrow.Captured
open MachCSL Allocation

variable {a : PAddr} {b : BootConfig}

theorem guard (page : Page b a) : Encode.guardMask &&& a = 0 :=
  (Encode.Fits.page page).guard

theorem encoded (page : Page b a) : (Encode.encoded a 0).toNat = a.toNat / 4 + 1 :=
  (Encode.Fits.page page).encoded

theorem pointer (page : Page b a) : Encode.encoded a 0 = kPtr ((a >>> 12).setWidth 44) :=
  (Encode.Fits.page page).pointer

theorem decode (page : Page b a) : ((Encode.encoded a 0) <<< 2) &&& Setup.ppnMask = a :=
  (Encode.Fits.page page).decode

end M0.Runtime.Metadata.Borrow.Captured
