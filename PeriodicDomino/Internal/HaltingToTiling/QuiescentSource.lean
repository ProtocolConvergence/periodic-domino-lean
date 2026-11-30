module

/-
Compose the initialized universal source with semantic quiescent normalization.
The computable reduction below still outputs the existing finite prefix code.
The separate NormalizationComputability and NormalizedTables modules now
provide uniformly primitive-recursive finite table descriptions. This module
itself makes no computability claim about dependent subtype choices.
-/
public import PeriodicDomino.Internal.HaltingToTiling.QuiescentNormalization
public import PeriodicDomino.Internal.HaltingToTiling.InitializerComputability

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.QuiescentSource

open Turing StateTransition UniversalMachine

/-- Acceptance by a finite total machine, starting on blank tape and eventually
quiescent on blank tape at the original absolute head position. -/
def AcceptsPrefix (code : List (TM0.Stmt Alphabet)) : Prop :=
  Reaches (LocatedMachine.step (QuiescentNormalization.machine
    (BlankInitializer.finiteMachine code UniversalMachine.finiteMachine)))
    QuiescentNormalization.initial QuiescentNormalization.final

theorem acceptsPrefix_iff (code : List (TM0.Stmt Alphabet)) :
    AcceptsPrefix code ↔ BlankInitializer.Universal.HaltsBlank code :=
  QuiescentNormalization.reaches_final_iff _

theorem code_correct (c : Nat.Partrec.Code) :
    (c.eval 0).Dom ↔ AcceptsPrefix (BlankInitializer.Universal.codeToPrefix c) :=
  (BlankInitializer.Universal.codeToPrefix_correct c).trans (acceptsPrefix_iff _).symm

theorem halting_manyOneReducible_quiescent :
    (fun c : Nat.Partrec.Code => (c.eval 0).Dom) ≤₀ AcceptsPrefix :=
  ⟨BlankInitializer.Universal.codeToPrefix,
    BlankInitializer.Universal.primrec_codeToPrefix.to_comp, code_correct⟩

theorem acceptsPrefix_not_computable : ¬ ComputablePred AcceptsPrefix := by
  intro h
  exact ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible halting_manyOneReducible_quiescent h)

end PeriodicDomino.Internal.HaltingToTiling.QuiescentSource
