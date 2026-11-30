module

/-
Finite-control blank-start normalization. A total TM0 machine marks its origin,
simulates the source, and replaces a source halt by finite tape cleanup. It
reaches the blank, origin-headed final state iff the source halts. The final
state is quiescent; the normalized machine itself never halts.
-/
public import PeriodicDomino.Internal.HaltingToTiling.MarkedSimulation

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.QuiescentNormalization

open Turing StateTransition TapeCleanup

inductive State (Q : Type)
  | init
  | sim (q : MarkedSimulation.State Q)
  | clean (phase : Phase)
  deriving DecidableEq, Inhabited, Fintype

variable {Γ Q : Type} [Inhabited Γ] [Inhabited Q]

def machine (M : TM0.Machine Γ Q) : TM0.Machine (Cell Γ) (State Q)
  | .init, _ => some (.sim (.run default), .write (some (true, default)))
  | .sim q, a =>
      match MarkedSimulation.machine M q a with
      | none => some (.clean .seek, .write a)
      | some (q', op) => some (.sim q', op)
  | .clean phase, a => (TapeCleanup.machine phase a).map fun (phase', op) => (.clean phase', op)

def liftSim (c : LocatedMachine.Cfg (Cell Γ) (MarkedSimulation.State Q)) :
    LocatedMachine.Cfg (Cell Γ) (State Q) := (c.1, ⟨.sim c.2.q, c.2.Tape⟩)

def liftClean (c : LocatedMachine.Cfg (Cell Γ) Phase) :
    LocatedMachine.Cfg (Cell Γ) (State Q) := (c.1, ⟨.clean c.2.q, c.2.Tape⟩)

def initial : LocatedMachine.Cfg (Cell Γ) (State Q) := (0, ⟨.init, Tape.mk₁ []⟩)
def final : LocatedMachine.Cfg (Cell Γ) (State Q) := (0, ⟨.clean .done, Tape.mk₁ []⟩)

theorem machine_total (M : TM0.Machine Γ Q) (q : State Q) (a : Cell Γ) :
    ∃ next, machine M q a = some next := by
  cases q with
  | init => exact ⟨_, rfl⟩
  | sim q =>
    cases h : MarkedSimulation.machine M q a with
    | none => exact ⟨(.clean .seek, .write a), by simp [machine, h]⟩
    | some pair => rcases pair with ⟨q', op⟩; exact ⟨(.sim q', op), by simp [machine, h]⟩
  | clean phase =>
    obtain ⟨next, h⟩ := TapeCleanup.machine_total phase a
    exact ⟨(.clean next.1, next.2), by simp [machine, h]⟩

theorem initial_step (M : TM0.Machine Γ Q) :
    LocatedMachine.step (machine M) initial = some (liftSim MarkedSimulation.initial) := rfl

theorem step_sim (M : TM0.Machine Γ Q)
    (c : LocatedMachine.Cfg (Cell Γ) (MarkedSimulation.State Q)) :
    LocatedMachine.step (machine M) (liftSim c) =
      match LocatedMachine.step (MarkedSimulation.machine M) c with
      | none => some (liftClean (c.1, ⟨.seek, c.2.Tape⟩))
      | some d => some (liftSim d) := by
  cases h : MarkedSimulation.machine M c.2.q c.2.Tape.head with
  | none => simp [LocatedMachine.step, machine, liftSim, liftClean, h,
      LocatedMachine.displacement, BlankInitializer.act]
  | some pair =>
    rcases pair with ⟨q, op⟩
    simp [LocatedMachine.step, machine, liftSim, h]

theorem step_clean (M : TM0.Machine Γ Q) (c : LocatedMachine.Cfg (Cell Γ) Phase) :
    LocatedMachine.step (machine M) (liftClean c) = (runStep c).map liftClean := by
  cases h : TapeCleanup.machine c.2.q c.2.Tape.head with
  | none => simp [LocatedMachine.step, machine, liftClean, runStep, h]
  | some pair =>
    rcases pair with ⟨q, op⟩
    simp [LocatedMachine.step, machine, liftClean, runStep, h]

theorem sim_reaches (M : TM0.Machine Γ Q)
    {c d : LocatedMachine.Cfg (Cell Γ) (MarkedSimulation.State Q)}
    (h : Reaches (LocatedMachine.step (MarkedSimulation.machine M)) c d) :
    Reaches (LocatedMachine.step (machine M)) (liftSim c) (liftSim d) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    apply ih.tail
    rw [step_sim, hs]
    rfl

theorem clean_reaches (M : TM0.Machine Γ Q) {c d : LocatedMachine.Cfg (Cell Γ) Phase}
    (h : Reaches runStep c d) :
    Reaches (LocatedMachine.step (machine M)) (liftClean c) (liftClean d) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    apply ih.tail
    rw [step_clean, hs]
    rfl

/-- Source halting implies a blank final tape with the head at coordinate zero. -/
theorem halting_reaches_final (M : TM0.Machine Γ Q) (h : (TM0.eval M []).Dom) :
    Reaches (LocatedMachine.step (machine M)) initial final := by
  obtain ⟨d, hm, hv⟩ := MarkedSimulation.halting_with_valid_tape M h
  obtain ⟨hr, hh⟩ := mem_eval.mp hm
  apply Relation.ReflTransGen.head (b := liftSim MarkedSimulation.initial) (initial_step M)
  apply (sim_reaches M hr).trans
  apply Relation.ReflTransGen.head (b := liftClean (d.1, ⟨.seek, d.2.Tape⟩))
  · rw [step_sim, hh]
    rfl
  · exact clean_reaches M (MarkedTape.cleanup hv)

/-- Until a simulated halt has occurred, the normalized run stays inside the
embedded simulation. This rules out every premature cleanup/acceptance path. -/
theorem sim_or_halted (M : TM0.Machine Γ Q) {c : LocatedMachine.Cfg (Cell Γ) (State Q)}
    (h : Reaches (LocatedMachine.step (machine M)) (liftSim MarkedSimulation.initial) c) :
    (∃ d, Reaches (LocatedMachine.step (MarkedSimulation.machine M)) MarkedSimulation.initial d ∧
      liftSim d = c) ∨ (eval (LocatedMachine.step (MarkedSimulation.machine M)) MarkedSimulation.initial).Dom := by
  induction h with
  | refl => exact Or.inl ⟨_, Relation.ReflTransGen.refl, rfl⟩
  | @tail b c _ hs ih =>
    rcases ih with ⟨d, hd, rfl⟩ | hh
    · cases he : LocatedMachine.step (MarkedSimulation.machine M) d with
      | none => exact Or.inr (mem_eval.mpr ⟨hd, he⟩).1
      | some e =>
        rw [step_sim, he] at hs
        cases hs
        exact Or.inl ⟨e, hd.tail he, rfl⟩
    · exact Or.inr hh

/-- Reaching any cleanup state requires a genuine simulated halt. -/
theorem cleanup_implies_halting (M : TM0.Machine Γ Q) (p : ℤ) (phase : Phase) (t : Tape (Cell Γ))
    (h : Reaches (LocatedMachine.step (machine M)) initial (p, ⟨.clean phase, t⟩)) :
    (TM0.eval M []).Dom := by
  rcases h.cases_head with he | ⟨b, hb, hr⟩
  · have hq : (State.init : State Q) = .clean phase := congrArg (fun c => c.2.q) he
    cases hq
  · have he : b = liftSim MarkedSimulation.initial := Option.mem_unique hb (initial_step M)
    subst b
    rcases sim_or_halted M hr with ⟨d, _, hd⟩ | hh
    · have hq : State.sim d.2.q = .clean phase := congrArg (fun c => c.2.q) hd
      cases hq
    · exact (MarkedSimulation.halting_iff M).mp hh

/-- Exact blank-start halting → blank/origin/final-quiescent reachability contract. -/
theorem reaches_final_iff (M : TM0.Machine Γ Q) :
    Reaches (LocatedMachine.step (machine M)) initial final ↔ (TM0.eval M []).Dom :=
  ⟨cleanup_implies_halting M 0 .done (Tape.mk₁ []), halting_reaches_final M⟩

theorem final_fixed (M : TM0.Machine Γ Q) :
    LocatedMachine.step (machine M) final = some final := by
  change LocatedMachine.step (machine M) (liftClean (0, ⟨.done, Tape.mk₁ []⟩)) = _
  rw [step_clean, TapeCleanup.done_fixed]
  rfl

/-- A total next-configuration function for finite-time padding statements. -/
def next (M : TM0.Machine Γ Q) (c : LocatedMachine.Cfg (Cell Γ) (State Q)) :=
  (LocatedMachine.step (machine M) c).getD c

theorem step_next (M : TM0.Machine Γ Q) (c : LocatedMachine.Cfg (Cell Γ) (State Q)) :
    LocatedMachine.step (machine M) c = some (next M c) := by
  obtain ⟨⟨q, op⟩, he⟩ := machine_total M c.2.q c.2.Tape.head
  simp [next, LocatedMachine.step, he]

/-- Any finite number of additional steps preserves the blank final tape and
origin position. No bounded-time halting assumption is used. -/
theorem final_padding (M : TM0.Machine Γ Q) (n : ℕ) :
    (next M)^[n] final = final := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih, next, final_fixed]

/-- Acceptance is final-state reachability, not halting of this total machine. -/
theorem never_halts (M : TM0.Machine Γ Q) (word : List (Cell Γ)) :
    ¬ (TM0.eval (machine M) word).Dom := by
  change ¬ (eval (TM0.step (machine M)) ⟨default, Tape.mk₁ word⟩).Dom
  intro h
  have hm : (eval (TM0.step (machine M)) ⟨default, Tape.mk₁ word⟩).get h ∈
      eval (TM0.step (machine M)) ⟨default, Tape.mk₁ word⟩ := ⟨h, rfl⟩
  have hh := (mem_eval.mp hm).2
  let c := (eval (TM0.step (machine M)) ⟨default, Tape.mk₁ word⟩).get h
  change TM0.step (machine M) c = none at hh
  obtain ⟨⟨q, op⟩, he⟩ := machine_total M c.q c.Tape.head
  cases op <;> simp [TM0.step, he] at hh

end PeriodicDomino.Internal.HaltingToTiling.QuiescentNormalization
