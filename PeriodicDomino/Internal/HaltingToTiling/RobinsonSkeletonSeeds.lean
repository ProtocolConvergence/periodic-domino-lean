module

/-
The existing local seed theorems produce actual rank-one and rank-two skeletons.
No arbitrary-rank skeleton existence or outward sibling-growth rule is assumed.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonSkeletonBoundary

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles.CrossSkeleton

/-- A finite physical window; no injectivity or periodicity premise is needed. -/
def window {n : ℕ} (g : ℤ → ℤ → Tile) (x y : ℤ) (i j : Fin (n + 1)) : Tile :=
  g (x + (i.val : ℤ)) (y + (j.val : ℤ))

theorem window_block3 (g : ℤ → ℤ → Tile) (x y : ℤ) (i j : Fin 5) :
    block3 (window (n := 6) g x y) i j = window (n := 2) g (x + i.val) (y + j.val) := by
  funext u v
  simp [window, block3, subpatch, Nat.cast_add, add_assoc]

private theorem bumpedAt_cross : ∀ (r : Fin 4) (t : Tile), BumpedAt r t →
    IsCross t ∧ crossRotation t = r := by decide

private theorem rotation_of_clipped : ∀ (r : Fin 4) (t : Tile),
    (t = clippedCross r 0 ∨ t = clippedCross r 1) → crossRotation t = r := by decide

private theorem clipped_rotation : ∀ (r : Fin 4) (axis : Fin 2),
    crossRotation (clippedCross r axis) = r := by decide

/-- Every actual rank-one macro stencil supplies the corresponding skeleton. -/
theorem macro_skeleton {g : ℤ → ℤ → Tile} (x y : ℤ) (r : Fin 4)
    (hm : MacroCross3 (window g x y)) (hr : crossRotation (g (x + 1) (y + 1)) = r) :
    Skeleton g 1 r (x + 1) (y + 1) := by
  have h0 := bumpedAt_cross 0 _ (hm.corner 0)
  have h1 := bumpedAt_cross 1 _ (hm.corner 1)
  have h2 := bumpedAt_cross 2 _ (hm.corner 2)
  have h3 := bumpedAt_cross 3 _ (hm.corner 3)
  have hc := hm.center_clipped.1
  simp only [cornerX, cornerY] at h0 h1 h2 h3
  simpa [Skeleton, radius, window, add_assoc] using
    (show IsCross (window (n := 2) g x y 1 1) ∧
      crossRotation (window (n := 2) g x y 1 1) = r ∧
      (IsCross (window (n := 2) g x y 0 0) ∧ crossRotation (window (n := 2) g x y 0 0) = 0) ∧
      (IsCross (window (n := 2) g x y 2 0) ∧ crossRotation (window (n := 2) g x y 2 0) = 1) ∧
      (IsCross (window (n := 2) g x y 2 2) ∧ crossRotation (window (n := 2) g x y 2 2) = 2) ∧
      (IsCross (window (n := 2) g x y 0 2) ∧ crossRotation (window (n := 2) g x y 0 2) = 3)
      from ⟨hc, hr, h0, h1, h2, h3⟩)

/-- The actual seeded 7×7 theorem supplies rank two of the same skeleton used
by the unbounded boundary and corridor theorems. Matching is only local here. -/
theorem second_rank_skeleton {g : ℤ → ℤ → Tile} (x y : ℤ)
    (hi : ∀ i j, (window (n := 6) g x y i j).val < 40)
    (hg : GeometricPatch (window (n := 6) g x y))
    (hseed : window (n := 6) g x y 0 0 = 2 ∨ window (n := 6) g x y 0 0 = 3)
    (hzero : window (n := 6) g x y 1 1 = 0 ∨ window (n := 6) g x y 1 1 = 1) :
    ∃ r : Fin 4, Skeleton g 2 r (x + 3) (y + 3) := by
  obtain ⟨hnw, hne, hsw, hse, hneR, hswR, hseR, r, axis, he, _⟩ :=
    second_rank_nw hi hg hseed hzero
  have qnw := macro_skeleton x y 0
    (by simpa [window_block3] using hnw)
    (rotation_of_clipped 0 _ hzero)
  have qne := macro_skeleton (g := g) (x + 4) y 1
    (by simpa [window_block3] using hne)
    (by simpa [window, add_assoc] using rotation_of_clipped 1 _ hneR)
  have qsw := macro_skeleton (g := g) x (y + 4) 3
    (by simpa [window_block3] using hsw)
    (by simpa [window, add_assoc] using rotation_of_clipped 3 _ hswR)
  have qse := macro_skeleton (g := g) (x + 4) (y + 4) 2
    (by simpa [window_block3] using hse)
    (by simpa [window, add_assoc] using rotation_of_clipped 2 _ hseR)
  have hcenter : g (x + 3) (y + 3) = clippedCross r axis := he
  refine ⟨r, ?_⟩
  change IsCross (g (x + 3) (y + 3)) ∧ crossRotation (g (x + 3) (y + 3)) = r ∧
    Skeleton g 1 0 (x + 3 - 2) (y + 3 - 2) ∧
    Skeleton g 1 1 (x + 3 + 2) (y + 3 - 2) ∧
    Skeleton g 1 2 (x + 3 + 2) (y + 3 + 2) ∧
    Skeleton g 1 3 (x + 3 - 2) (y + 3 + 2)
  rw [show x + 3 - 2 = x + 1 by omega, show y + 3 - 2 = y + 1 by omega,
    show x + 3 + 2 = x + 4 + 1 by omega, show y + 3 + 2 = y + 4 + 1 by omega]
  exact ⟨hcenter ▸ (clippedCross_properties r axis).1,
    hcenter ▸ clipped_rotation r axis, qnw, qne, qse, qsw⟩

end PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles.CrossSkeleton
