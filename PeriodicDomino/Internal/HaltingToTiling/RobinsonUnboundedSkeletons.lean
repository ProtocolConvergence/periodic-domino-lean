module

/-
Arbitrary-rank skeleton existence is derived from actual geometric-plane
matching and interior membership, then excludes positive horizontal periods.
The separate arbitrary-period-vector adapter must not be skipped.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonSkeletonGrowth

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles.CrossSkeleton

private theorem bit_zero : ∀ b : Bool, b ≠ true → b.toNat = 0 := by decide

theorem GeometricPlane.bump_exists {g : ℤ → ℤ → Tile} (hg : GeometricPlane g) :
    ∃ x y : ℤ, Bumped (g x y) := by
  by_cases h00 : Bumped (g 0 0)
  · exact ⟨0, 0, h00⟩
  by_cases h10 : Bumped (g 1 0)
  · exact ⟨1, 0, h10⟩
  by_cases h01 : Bumped (g 0 1)
  · exact ⟨0, 1, h01⟩
  by_cases h11 : Bumped (g 1 1)
  · exact ⟨1, 1, h11⟩
  have hq := (hg 0 0).2.2.2.2
  simp only [zero_add] at hq
  rw [bit_zero _ h00, bit_zero _ h10, bit_zero _ h01, bit_zero _ h11] at hq
  omega

/-- Neither skeleton existence nor a hierarchy is a premise. Coverage gives
an actual bumped seed, and the proved growth theorem supplies every rank. -/
theorem unbounded_seeded {g : ℤ → ℤ → Tile} (hg : GeometricPlane g)
    (hi : ∀ x y, (g x y).val < 40) (k : ℕ) :
    ∃ (r : Fin 4) (x y : ℤ), SeededSkeleton g k r x y := by
  induction k with
  | zero =>
    obtain ⟨x, y, hb⟩ := hg.bump_exists
    exact ⟨crossRotation (g x y), x, y, seeded_zero hb⟩
  | succ k ih =>
    obtain ⟨r, x, y, hs⟩ := ih
    obtain ⟨s, hp⟩ := growth k hg hi r x y hs
    exact ⟨s, _, _, hp⟩

theorem unbounded_skeletons {g : ℤ → ℤ → Tile} (hg : GeometricPlane g)
    (hi : ∀ x y, (g x y).val < 40) (k : ℕ) :
    ∃ (r : Fin 4) (x y : ℤ), Skeleton g k r x y := by
  obtain ⟨r, x, y, hs⟩ := unbounded_seeded hg hi k
  exact ⟨r, x, y, hs.skeleton⟩

theorem no_horizontal_period {g : ℤ → ℤ → Tile} (hg : GeometricPlane g)
    (hi : ∀ x y, (g x y).val < 40) (m : ℕ) (hm : 0 < m)
    (hp : ∀ x y, g (x + m) y = g x y) : False :=
  unbounded_skeletons_exclude_period hg.cardinal (unbounded_skeletons hg hi) m hm hp

end PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles.CrossSkeleton
