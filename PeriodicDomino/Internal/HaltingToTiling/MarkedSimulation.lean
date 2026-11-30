module

/-
A finite-control TM0 simulator maintaining the visited-interval/origin invariant.
Moves use an extra arrival state to mark the newly scanned cell. Halts are
preserved here; replacing them by TapeCleanup is a separate continuation step.
-/
public import PeriodicDomino.Internal.HaltingToTiling.MarkedTape
public import Mathlib.Data.Fintype.Sum

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.MarkedSimulation

open Turing StateTransition TapeCleanup

inductive State (Q : Type)
  | run (q : Q)
  | arrive (q : Q)
  deriving DecidableEq

def stateEquiv {Q : Type} : State Q ≃ Q ⊕ Q where
  toFun | .run q => .inl q | .arrive q => .inr q
  invFun | .inl q => .run q | .inr q => .arrive q
  left_inv s := by cases s <;> rfl
  right_inv s := by cases s <;> rfl

instance {Q : Type} [Fintype Q] : Fintype (State Q) :=
  Fintype.ofEquiv (Q ⊕ Q) stateEquiv.symm

instance {Q : Type} [Inhabited Q] : Inhabited (State Q) := ⟨.run default⟩

variable {Γ Q : Type} [Inhabited Γ] [Inhabited Q]

def machine (M : TM0.Machine Γ Q) : TM0.Machine (Cell Γ) (State Q)
  | .run q, a => (M q (MarkedTape.forget a)).map fun (q', op) =>
      match op with
      | .write x => (.run q', .write (some ((MarkedTape.visit a).1, x)))
      | .move d => (.arrive q', .move d)
  | .arrive q, a => some (.run q, .write (some (MarkedTape.visit a)))

def Related (c : TM0.Cfg Γ Q) (d : LocatedMachine.Cfg (Cell Γ) (State Q)) : Prop :=
  d.2.q = .run c.q ∧ MarkedTape.Valid d.1 d.2.Tape ∧ d.2.Tape.map MarkedTape.forget = c.Tape

theorem respects (M : TM0.Machine Γ Q) :
    Respects (TM0.step M) (LocatedMachine.step (machine M)) Related := by
  rintro ⟨q, t⟩ ⟨p, s, mt⟩ ⟨hs, hv, ht⟩
  change s = .run q at hs
  change mt.map MarkedTape.forget = t at ht
  change MarkedTape.Valid p mt at hv
  subst s t
  cases h : M q (MarkedTape.forget mt.head) with
  | none => simp [TM0.step, Tape.map, h, LocatedMachine.step, machine]
  | some op =>
    rcases op with ⟨q', op⟩
    cases op with
    | write x =>
      simp only [TM0.step, Tape.map_fst, h, Option.map_some]
      refine ⟨(p, ⟨.run q', MarkedTape.write x mt⟩),
        ⟨rfl, MarkedTape.valid_write hv x, MarkedTape.forget_write x mt⟩, ?_⟩
      apply Relation.TransGen.single
      simp [LocatedMachine.step, machine, h, LocatedMachine.displacement,
        BlankInitializer.act, MarkedTape.write]
    | move d =>
      simp only [TM0.step, Tape.map_fst, h, Option.map_some]
      refine ⟨(p + LocatedMachine.displacement (TM0.Stmt.move (Γ := Cell Γ) d),
        ⟨.run q', MarkedTape.move d mt⟩),
        ⟨rfl, MarkedTape.valid_move hv d, MarkedTape.forget_move d mt⟩, ?_⟩
      apply Relation.TransGen.head
        (b := (p + LocatedMachine.displacement (TM0.Stmt.move (Γ := Cell Γ) d),
          ⟨.arrive q', mt.move d⟩))
      · simp [LocatedMachine.step, machine, h, LocatedMachine.displacement,
          BlankInitializer.act]
      · apply Relation.TransGen.single
        simp [LocatedMachine.step, machine, LocatedMachine.displacement,
          BlankInitializer.act, MarkedTape.move, MarkedTape.mark]

def initial : LocatedMachine.Cfg (Cell Γ) (State Q) :=
  (0, ⟨.run default, Tape.mk₁ [some (true, default)]⟩)

theorem initial_related : Related (⟨default, Tape.mk₁ []⟩ : TM0.Cfg Γ Q) initial := by
  refine ⟨rfl, MarkedTape.valid_initial, ?_⟩
  change (Tape.mk₁ [some (true, default)] : Tape (Cell Γ)).map MarkedTape.forget = Tape.mk₁ []
  rw [Tape.map_mk₁]
  apply congrArg (Tape.mk' (ListBlank.mk []))
  exact Quotient.sound' (Or.inr ⟨1, rfl⟩)

theorem halting_iff (M : TM0.Machine Γ Q) :
    (eval (LocatedMachine.step (machine M)) initial).Dom ↔ (TM0.eval M []).Dom :=
  tr_eval_dom (respects M) initial_related

/-- If the original halts, the simulated terminal tape meets the cleanup
invariant, including its absolute origin coordinate. -/
theorem halting_with_valid_tape (M : TM0.Machine Γ Q) (h : (TM0.eval M []).Dom) :
    ∃ d, d ∈ eval (LocatedMachine.step (machine M)) initial ∧
      MarkedTape.Valid d.1 d.2.Tape := by
  have hm : (eval (TM0.step M) ⟨default, Tape.mk₁ []⟩).get h ∈
      eval (TM0.step M) ⟨default, Tape.mk₁ []⟩ := ⟨h, rfl⟩
  obtain ⟨d, hd, hm⟩ := tr_eval (respects M) initial_related hm
  exact ⟨d, hm, hd.2.1⟩

end PeriodicDomino.Internal.HaltingToTiling.MarkedSimulation
