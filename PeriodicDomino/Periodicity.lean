module

public import PeriodicDomino.Basic

public section

namespace PeriodicDomino.Wang

/-- Two distinct rows with matching south-edge traces along translated rays suffice for a
torus tiling. Both rays run east; neither trace need be periodic. -/
theorem hasPeriodicTiling_of_matching_row_rays {s : Finset Tile} {f : ℤ → ℤ → Tile}
    (hf : IsTiling s f) (upper lower a b : ℤ) (rows : upper < lower)
    (seam : ∀ n : ℤ, 0 ≤ n →
      (f upper (a + n)).S = (f lower (b + n)).S) : HasPeriodicTiling s := by
  sorry

end PeriodicDomino.Wang
