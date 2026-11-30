module

/-
TM0 execution with a ghost absolute head position. The transition still reads
only the scanned symbol; the integer is for proofs, not extra machine control.
A blank tape alone cannot certify return to the original head position.
-/
public import PeriodicDomino.Internal.HaltingToTiling.BlankInitializer

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.LocatedMachine

open Turing StateTransition

variable {Γ Q : Type} [Inhabited Γ] [Inhabited Q]

abbrev Cfg (Γ Q : Type) [Inhabited Γ] := ℤ × TM0.Cfg Γ Q

def displacement : TM0.Stmt Γ → ℤ
  | .move .left => -1
  | .move .right => 1
  | .write _ => 0

def step (M : TM0.Machine Γ Q) (c : Cfg Γ Q) : Option (Cfg Γ Q) :=
  (M c.2.q c.2.Tape.head).map fun (q, op) =>
    (c.1 + displacement op, ⟨q, BlankInitializer.act op c.2.Tape⟩)

theorem project_step (M : TM0.Machine Γ Q) (c : Cfg Γ Q) :
    (step M c).map Prod.snd = TM0.step M c.2 := by
  cases h : M c.2.q c.2.Tape.head with
  | none => simp [step, TM0.step, h]
  | some p =>
    rcases p with ⟨q, op⟩
    cases op <;> simp [step, TM0.step, h, BlankInitializer.act]

theorem project_reaches (M : TM0.Machine Γ Q) {c d : Cfg Γ Q}
    (h : Reaches (step M) c d) : Reaches (TM0.step M) c.2 d.2 := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b d _ h ih =>
    apply ih.tail
    rw [← project_step M b, h]
    rfl

/-- Every ordinary finite run has a located lift from any starting position. -/
theorem lift_reaches (M : TM0.Machine Γ Q) {c d : TM0.Cfg Γ Q}
    (h : Reaches (TM0.step M) c d) (p : ℤ) :
    ∃ q, Reaches (step M) (p, c) (q, d) := by
  induction h with
  | refl => exact ⟨p, Relation.ReflTransGen.refl⟩
  | @tail b d _ h ih =>
    obtain ⟨q, hq⟩ := ih
    have hh : (step M (q, b)).map Prod.snd = some d := (project_step M _).trans h
    obtain ⟨⟨r, e⟩, hs, he⟩ := Option.map_eq_some_iff.mp hh
    cases he
    exact ⟨r, hq.tail hs⟩

end PeriodicDomino.Internal.HaltingToTiling.LocatedMachine
