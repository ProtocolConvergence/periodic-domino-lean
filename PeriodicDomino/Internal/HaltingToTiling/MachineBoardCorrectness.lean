module

/-
A program halts on input zero if and only if its NW-deterministic Wang tiles
admit a tiling with a nonzero period vector.
-/
public import PeriodicDomino.Internal.HaltingToTiling.MachineBoardCompleteness
public import PeriodicDomino.Internal.HaltingToTiling.MachineBoardDecoding

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles.Normalized.Universal

/-- Convert the whole combined system first; only then locate and decode its
computation square. No original occurrence is assumed to survive conversion. -/
theorem pdp_halts (c : Nat.Partrec.Code) (hp : PeriodicDomino.Wang.PDP (codeToTiles c)) : (c.eval 0).Dom := by
  classical
  obtain ⟨k, g, hg⟩ := torus_of_pdp (MachineTileRows.Normalized.Universal.code_functional c)
    (code_palette_valid c) hp
  exact torus_halts c hg

/-- Semantic halting equivalence for the original compiled source family.
This does not assume or assert that the combined map is computable. -/
theorem code_correct (c : Nat.Partrec.Code) : (c.eval 0).Dom ↔ PeriodicDomino.Wang.PDP (codeToTiles c) :=
  ⟨halts_pdp c, pdp_halts c⟩

end PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles.Normalized.Universal
