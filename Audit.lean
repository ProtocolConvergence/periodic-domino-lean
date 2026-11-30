module

import Solution

/-- info: 'PeriodicDomino.Wang.restricted_undecidable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PeriodicDomino.Wang.restricted_undecidable

/-- info: 'PeriodicDomino.Wang.undecidable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PeriodicDomino.Wang.undecidable

/-- info: 'PeriodicDomino.Wang.halting_manyOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PeriodicDomino.Wang.halting_manyOne

/-- info: 'PeriodicDomino.Wang.hasPeriodicTiling_of_matching_row_rays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PeriodicDomino.Wang.hasPeriodicTiling_of_matching_row_rays

open PeriodicDomino.Wang in
example {s : Finset Tile} {f : ℤ → ℤ → Tile} (hf : IsTiling s f)
    (u l a b : ℤ) (rows : u < l)
    (west : ∀ n : ℤ, 0 ≤ n → (f u (a - n)).S = (f l (b - n)).S) : HasPeriodicTiling s := by
  apply (hasPeriodicTiling_mirror_iff s).mp
  apply hasPeriodicTiling_of_matching_row_rays hf.mirror u l (-a) (-b) rows
  intro n hn
  simpa [mirrorGrid, Tile.mirror, sub_eq_add_neg, add_comm] using west n hn

open PeriodicDomino.Wang in
example {s : Finset Tile} {f : ℤ → ℤ → Tile} (hf : IsTiling s f)
    (left right a b : ℤ) (cols : left < right)
    (east : ∀ n : ℤ, 0 ≤ n → (f (a+n) left).E = (f (b+n) right).E) : HasPeriodicTiling s :=
  (hasPeriodicTiling_transpose_iff s).mp
    (hasPeriodicTiling_of_matching_row_rays hf.transpose left right a b cols east)
