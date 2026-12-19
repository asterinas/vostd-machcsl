import LeanRV64D.SpecializationArchSem

namespace MachCSL

open Sail.ArchSem LeanRV64D

instance {E : Type} [Effect E] : LawfulMonad (FreeM E) := by
  refine LawfulMonad.mk' _ ?_ ?_ ?_
  · intro α m
    change m.bind FreeM.pure = m
    induction m with
    | pure => rfl
    | impure op k ih => simp only [FreeM.bind, ih]
  · intros; rfl
  · intro α β γ m f g
    change (m.bind f).bind g = m.bind (fun x => (f x).bind g)
    induction m with
    | pure => rfl
    | impure op k ih => simp only [FreeM.bind, ih]

variable {ε α β : Type}

/-- Interpret early returns separately from architectural events and model errors. -/
def runE : SailME ε α → SailM (Except ε α)
  | .pure a => .pure (.ok a)
  | .impure (.error e) _ => .pure (.error e)
  | .impure (.ok op) k => .impure op (fun v => runE (k v))

def bindCont (f : α → SailME ε β) : Except ε α → SailM (Except ε β)
  | .ok a => runE (f a)
  | .error e => pure (.error e)

theorem bindCont_ok (f : α → SailME ε β) (a : α) :
    bindCont f (.ok a) = runE (f a) := rfl

theorem bindCont_error (f : α → SailME ε β) (e : ε) :
    bindCont f (.error e) = pure (.error e) := rfl

theorem runE_pure (a : α) : runE (pure a : SailME ε α) = pure (.ok a) := rfl

theorem runE_bind (m : SailME ε α) (f : α → SailME ε β) :
    runE (m >>= f) = runE m >>= bindCont f := by
  change runE (m.bind f) = (runE m).bind (bindCont f)
  induction m with
  | pure => rfl
  | impure op k ih =>
    cases op with
    | error => rfl
    | ok op => simp only [runE, FreeM.bind, ih]

theorem run_SailME_throw (e : ε) :
    runE (SailME.throw e : SailME ε α) = pure (.error e) := rfl

theorem run_liftM (m : SailM α) :
    runE (liftM m : SailME ε α) = m >>= fun a => pure (.ok a) := by
  induction m with
  | pure => rfl
  | impure op k ih =>
    change FreeM.impure op (fun v => runE (liftM (k v) : SailME ε α)) =
      FreeM.impure op (fun v => k v >>= fun a => pure (.ok a))
    simp only [ih]

def escape : Except α α → SailM α
  | .error v | .ok v => pure v

theorem escape_ok (v : α) : escape (.ok v) = pure v := rfl
theorem escape_error (v : α) : escape (.error v) = pure v := rfl

theorem sailME_run (m : SailME α α) : SailME.run m = runE m >>= escape := by
  induction m with
  | pure => rfl
  | impure op k ih =>
    cases op with
    | error => rfl
    | ok op =>
      change FreeM.impure op (fun v => SailME.run (k v)) =
        FreeM.impure op (fun v => runE (k v) >>= escape)
      simp only [ih]

end MachCSL
