module

public import PeriodicDomino.Internal.HaltingToTiling.MachineBoardComputability
public import PeriodicDomino.Internal.ActionWang

@[expose] public section

namespace PeriodicDomino.Wang
open Nat.Partrec ActionWang PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles.Normalized.Universal

/-- The map itself can be reused for reductions with promises on their inputs. -/
noncomputable def fromHalting (c : Code) := encoded (codeToTiles c)

theorem computable_fromHalting : Computable fromHalting :=
  computable_encoded.comp computable_codeToTiles

theorem fromHalting_correct (c : Code) : (c.eval 0).Dom ↔ HasPeriodicTiling (fromHalting c) :=
  (code_correct c).trans (encoded_correct _)

theorem fromHalting_restricted (c : Code) :
    let s := fromHalting c
    NWDeterministic s ∧ NWCommutative s ∧ SEIdentical s ∧
      ParentIncompatible s ∧ GrandparentIncompatible s := encoded_restricted _

theorem ActionWang.noDecider :
    ¬ ∃ P : Finset Tile → Prop, ComputablePred P ∧
      ∀ s, NWDeterministic s ∧ NWCommutative s ∧ SEIdentical s ∧
        ParentIncompatible s ∧ GrandparentIncompatible s → (P s ↔ HasPeriodicTiling s) := by
  rintro ⟨P, hp, he⟩
  have red : (fun c : Code => (c.eval 0).Dom) ≤₀ P :=
    ⟨fromHalting, computable_fromHalting, fun c =>
      (fromHalting_correct c).trans ((he _ (fromHalting_restricted c)).symm)⟩
  exact ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible red hp)

theorem halting_manyOne : (fun c : Code => (c.eval 0).Dom) ≤₀ HasPeriodicTiling :=
  ⟨fromHalting, computable_fromHalting, fromHalting_correct⟩

end PeriodicDomino.Wang
