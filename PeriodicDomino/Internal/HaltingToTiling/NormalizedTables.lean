module

/-
Finite-table semantics and the effective normalized source family. Table runs
use stored rows only. The family is closed and deterministic, with total rows
for every supported state/symbol, and acceptance is exactly source halting.
-/
public import PeriodicDomino.Internal.HaltingToTiling.NormalizationComputability

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.NormalizedTables

open Turing StateTransition TapeCleanup QuiescentNormalization NormalizationComputability

variable {Γ Q : Type} [Inhabited Γ] [Inhabited Q]

abbrev Row (Γ Q : Type) := State Q × Cell Γ × (State Q × Cell Γ × Option Bool)

/-- One actual stored write/move/stay row, not an implicit idle or fallback. -/
def TableStep (rows : List (Row Γ Q))
    (c d : LocatedMachine.Cfg (Cell Γ) (State Q)) : Prop :=
  ∃ cmd, (c.2.q, c.2.Tape.head, cmd) ∈ rows ∧ runCommand cmd c = d

def Accepts (rows : List (Row Γ Q)) : Prop :=
  Relation.ReflTransGen (TableStep rows) initial final

variable [Fintype Γ]

theorem tableStep_iff (M : TM0.Machine Γ Q) (start : Q) (qs : List Q)
    (c d : LocatedMachine.Cfg (Cell Γ) (State Q)) :
    TableStep (table M start qs) c d ↔
      Supported qs c.2.q ∧ LocatedMachine.step (machineAt M start) c = some d := by
  constructor
  · rintro ⟨cmd, hm, hd⟩
    obtain ⟨hq, rfl⟩ := (mem_table M start qs _ _ cmd).mp hm
    exact ⟨hq, (step_eq_command M start c).trans (congrArg some hd)⟩
  · rintro ⟨hq, hs⟩
    refine ⟨command M start c.2.q c.2.Tape.head, (mem_table M start qs _ _ _).mpr ⟨hq, rfl⟩, ?_⟩
    exact Option.some.inj ((step_eq_command M start c).symm.trans hs)

theorem table_deterministic (M : TM0.Machine Γ Q) (start : Q) (qs : List Q)
    (q : State Q) (a : Cell Γ) (v w : State Q × Cell Γ × Option Bool)
    (hv : (q, a, v) ∈ table M start qs) (hw : (q, a, w) ∈ table M start qs) : v = w :=
  ((mem_table M start qs q a v).mp hv).2.symm.trans ((mem_table M start qs q a w).mp hw).2

theorem table_reaches_iff (M : TM0.Machine Γ Q) (start : Q) (qs : List Q)
    (hstart : start ∈ qs)
    (hclosed : ∀ q ∈ qs, ∀ a v, M q a = some v → v.1 ∈ qs)
    (c d : LocatedMachine.Cfg (Cell Γ) (State Q)) (hc : Supported qs c.2.q) :
    Relation.ReflTransGen (TableStep (table M start qs)) c d ↔
      Reaches (LocatedMachine.step (machineAt M start)) c d := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact ih.tail ((tableStep_iff M start qs _ _).mp hs).2
  · intro h
    have lift : Supported qs d.2.q ∧ Relation.ReflTransGen (TableStep (table M start qs)) c d := by
      induction h with
      | refl => exact ⟨hc, Relation.ReflTransGen.refl⟩
      | @tail b d _ hs ih =>
        obtain ⟨⟨r, op⟩, he⟩ := machineAt_total M start b.2.q b.2.Tape.head
        have hd := supported_step M start qs hstart hclosed b.2.q r b.2.Tape.head op ih.1 he
        refine ⟨?_, ih.2.tail ((tableStep_iff M start qs b d).mpr ⟨ih.1, hs⟩)⟩
        simp only [LocatedMachine.step, he, Option.map_some] at hs
        cases hs
        exact hd
    exact lift.2

namespace Prefix

variable [Fintype Q]

/-- The original infinite label representation has finite, effectively listed
support for each prefix. Its initial root is supplied explicitly. -/
noncomputable def sourceTable (M : TM0.Machine Γ Q) (code : List (TM0.Stmt Γ)) :
    List (Row Γ (BlankInitializer.State Γ Q)) :=
  table (BlankInitializer.machine M) (.inl code) (BlankInitializer.supportList code)

omit [Inhabited Γ] [Inhabited Q] [Fintype Γ] in
theorem prefix_start_mem (code : List (TM0.Stmt Γ)) :
    Sum.inl code ∈ BlankInitializer.supportList (Q := Q) code :=
  (BlankInitializer.mem_supportList _ _).mpr ((BlankInitializer.inl_mem_support code code).mpr ⟨[], rfl⟩)

omit [Inhabited Γ] [Fintype Γ] in
theorem prefix_closed (M : TM0.Machine Γ Q) (code : List (TM0.Stmt Γ)) :
    ∀ q ∈ BlankInitializer.supportList code, ∀ a v,
      BlankInitializer.machine M q a = some v → v.1 ∈ BlankInitializer.supportList code := by
  intro q hq a v hv
  apply (BlankInitializer.mem_supportList _ _).mpr
  exact (BlankInitializer.machine_supports M code).2 hv
    ((BlankInitializer.mem_supportList _ _).mp hq)

theorem accepts_iff (M : TM0.Machine Γ Q) (code : List (TM0.Stmt Γ)) :
    Accepts (sourceTable M code) ↔
      (eval (TM0.step (BlankInitializer.machine M)) ⟨.inl code, Tape.mk₁ []⟩).Dom := by
  exact (table_reaches_iff (BlankInitializer.machine M) (.inl code)
    (BlankInitializer.supportList code) (prefix_start_mem code) (prefix_closed M code)
    initial final trivial).trans (machineAt_correct (BlankInitializer.machine M) (.inl code))

theorem word_correct (M : TM0.Machine Γ Q) (word : List Γ) :
    Accepts (sourceTable M (BlankInitializer.program word)) ↔ (TM0.eval M word).Dom :=
  (accepts_iff M _).trans (BlankInitializer.blank_halting_iff M word)

variable [Primcodable Γ] [Primcodable Q]

theorem primrec_sourceTable (M : TM0.Machine Γ Q) : Primrec (sourceTable M) :=
  (primrec_table (BlankInitializer.machine M) (BlankInitializer.primrec_machine M)).comp
    (Primrec.sumInl.pair BlankInitializer.primrec_supportList)

end Prefix

namespace Universal

open UniversalMachine

noncomputable def codeToTable (c : Nat.Partrec.Code) :
    List (Row Alphabet (BlankInitializer.State Alphabet Control)) :=
  Prefix.sourceTable UniversalMachine.finiteMachine (BlankInitializer.Universal.codeToPrefix c)

theorem primrec_codeToTable : Primrec codeToTable :=
  (Prefix.primrec_sourceTable _).comp BlankInitializer.Universal.primrec_codeToPrefix

theorem code_correct (c : Nat.Partrec.Code) :
    (c.eval 0).Dom ↔ Accepts (codeToTable c) :=
  (finite_halting_iff c).symm.trans (Prefix.word_correct UniversalMachine.finiteMachine (input c)).symm

theorem halting_manyOneReducible_tables :
    (fun c : Nat.Partrec.Code => (c.eval 0).Dom) ≤₀
      (Accepts : List (Row Alphabet (BlankInitializer.State Alphabet Control)) → Prop) :=
  ⟨codeToTable, primrec_codeToTable.to_comp, code_correct⟩

theorem accepts_not_computable :
    ¬ ComputablePred (Accepts : List (Row Alphabet (BlankInitializer.State Alphabet Control)) → Prop) := by
  intro h
  exact ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible halting_manyOneReducible_tables h)

end Universal
end PeriodicDomino.Internal.HaltingToTiling.NormalizedTables
