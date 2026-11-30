module

public import PeriodicDomino.Internal.Halting
public import PeriodicDomino.Periodicity
public import PeriodicDomino.Symmetry

public section

namespace PeriodicDomino.Wang

theorem undecidable : ¬ ComputablePred HasPeriodicTiling := by
  exact fun h => ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible halting_manyOne h)

/-- No total computable test agrees with periodic tilability on all promised inputs. -/
abbrev UndecidableOn (promise : Finset Tile → Prop) : Prop :=
  ¬ ∃ P : Finset Tile → Prop, ComputablePred P ∧
    ∀ s, promise s → (P s ↔ HasPeriodicTiling s)

theorem restricted_undecidable :
    UndecidableOn (fun s =>
      NWDeterministic s ∧ NWCommutative s ∧ SEIdentical s ∧
      ParentIncompatible s ∧ GrandparentIncompatible s) := by
  exact ActionWang.noDecider

private theorem weaken {promise : Finset Tile → Prop}
    (h : ∀ s, NWDeterministic s ∧ NWCommutative s ∧ SEIdentical s ∧
      ParentIncompatible s ∧ GrandparentIncompatible s → promise s) :
    UndecidableOn promise := by
  rintro ⟨P, hp, agrees⟩
  exact restricted_undecidable ⟨P, hp, fun s hs => agrees s (h s hs)⟩

theorem nw_deterministic_undecidable : UndecidableOn NWDeterministic := by
  exact weaken fun _ h => h.1

theorem nw_commutative_undecidable : UndecidableOn NWCommutative := by
  exact weaken fun _ h => h.2.1

theorem se_identical_undecidable : UndecidableOn SEIdentical := by
  exact weaken fun _ h => h.2.2.1

theorem parent_incompatible_undecidable : UndecidableOn ParentIncompatible := by
  exact weaken fun _ h => h.2.2.2.1

theorem grandparent_incompatible_undecidable : UndecidableOn GrandparentIncompatible := by
  exact weaken fun _ h => h.2.2.2.2

end PeriodicDomino.Wang
