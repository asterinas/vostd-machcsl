# vendored lean-sail (free-monad V1 interface)

Copy of https://github.com/rems-project/lean-sail at commit
`17f8a54a72276e2c8281300c49d2df94bc18b873` (2026-09-02), with:

- `lean-toolchain` follows the parent project's stable channel (tested with Lean 4.37.1).
- `Sail/ConcurrencyInterfaceV1.lean` rewritten so that `PreSailM` is a *free
  monad* over an explicit `Outcome` event type (register/memory/trace events)
  instead of an `EStateM` state monad -- see the header of that file.  The
  primitive surface used by Sail's Lean backend is unchanged;
- `Sail/Sail.lean`: `main_of_sail_main` runs the model through the new
  reference interpreter (`PreSailM.interp`) and takes a `PaToNat` instance.

The local port also gives finite choices an explicit `Nat` type in
`Sail/ArchSemSequential.lean` and qualifies the `PreSail` namespace in
`Sail/Sail.lean` for Lean 4.37.
