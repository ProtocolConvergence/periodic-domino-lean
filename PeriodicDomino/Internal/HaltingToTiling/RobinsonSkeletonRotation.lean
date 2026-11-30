module

/-
Geometric rotation of actual bumped-leaf skeletons and their growth statements.
Only cardinal/bump geometry is rotated; Kari diagonal-label covariance is not
claimed. No growth statement is assumed by the skeleton predicate.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonSeededSkeleton

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles.CrossSkeleton

def turnPlane (g : ℤ → ℤ → Tile) (x y : ℤ) : Tile := turnTile (g y (-x))

theorem turnPlane_four (g : ℤ → ℤ → Tile) :
    turnPlane (turnPlane (turnPlane (turnPlane g))) = g := by
  funext x y
  simp only [turnPlane, neg_neg, turnTile_four]

theorem turnPlane_interior {g : ℤ → ℤ → Tile} (hi : ∀ x y, (g x y).val < 40) :
    ∀ x y, (turnPlane g x y).val < 40 :=
  fun x y => turnTile_interior _ (hi y (-x))

theorem GeometricPlane.turn {g : ℤ → ℤ → Tile}
    (hg : GeometricPlane g) (hi : ∀ x y, (g x y).val < 40) : GeometricPlane (turnPlane g) := by
  intro x y
  have h := (hg y (-(x + 1))).turn (hi _ _) (hi _ _) (hi _ _) (hi _ _)
  simpa only [turnPlane, show -(x + 1) + 1 = -x by omega] using h

private theorem turn_kind : ∀ (r : Fin 4) (t : Tile),
    IsCross t → crossRotation t = r →
    IsCross (turnTile t) ∧ crossRotation (turnTile t) = r + 1 := by decide

theorem SeededSkeleton.turn {g : ℤ → ℤ → Tile} {k : ℕ} {r : Fin 4} {x y : ℤ}
    (h : SeededSkeleton g k r x y) : SeededSkeleton (turnPlane g) k (r + 1) (-y) x := by
  induction k generalizing r x y with
  | zero =>
    have hr := turn_kind r (g x y) h.skeleton.1 h.skeleton.2
    constructor
    · simpa only [Skeleton, turnPlane, neg_neg] using hr
    · simpa only [BumpedLeaves, Bumped, turnPlane, neg_neg, turnTile_bump] using h.leaves
  | succ k ih =>
    have hr := turn_kind r (g x y) h.skeleton.1 h.skeleton.2.1
    have hnw : SeededSkeleton (turnPlane g) k 0
        (-y - (radius k + 1 : ℕ)) (x - (radius k + 1 : ℕ)) := by
      convert ih h.sw using 1 <;> omega
    have hne : SeededSkeleton (turnPlane g) k 1
        (-y + (radius k + 1 : ℕ)) (x - (radius k + 1 : ℕ)) := by
      convert ih h.nw using 1 <;> omega
    have hse : SeededSkeleton (turnPlane g) k 2
        (-y + (radius k + 1 : ℕ)) (x + (radius k + 1 : ℕ)) := by
      convert ih h.ne using 1 <;> omega
    have hsw : SeededSkeleton (turnPlane g) k 3
        (-y - (radius k + 1 : ℕ)) (x + (radius k + 1 : ℕ)) := by
      convert ih h.se using 1 <;> omega
    constructor
    · refine ⟨?_, ?_, hnw.skeleton, hne.skeleton, hse.skeleton, hsw.skeleton⟩
      · simpa only [turnPlane, neg_neg] using hr.1
      · simpa only [turnPlane, neg_neg] using hr.2
    · exact ⟨hnw.leaves, hne.leaves, hse.leaves, hsw.leaves⟩

theorem SeededSkeleton.unturn {g : ℤ → ℤ → Tile} {k : ℕ} {r : Fin 4} {x y : ℤ}
    (h : SeededSkeleton (turnPlane g) k r x y) :
    SeededSkeleton g k (r + 1 + 1 + 1) y (-x) := by
  simpa only [turnPlane_four, neg_neg] using h.turn.turn.turn

def parentDX (r : Fin 4) : ℤ := ![1, -1, -1, 1] r
def parentDY (r : Fin 4) : ℤ := ![1, 1, -1, -1] r

/-- The one-step growth assertion, stated separately from the skeleton.
It preserves genuinely bumped leaves and forces all four oriented children. -/
def Growth (g : ℤ → ℤ → Tile) (k : ℕ) (r : Fin 4) : Prop := ∀ x y,
  SeededSkeleton g k r x y → ∃ s : Fin 4,
    SeededSkeleton g (k + 1) s
      (x + (radius k + 1 : ℕ) * parentDX r) (y + (radius k + 1 : ℕ) * parentDY r)

private theorem parentDX_turn : ∀ r : Fin 4, parentDX (r + 1) = -parentDY r := by decide
private theorem parentDY_turn : ∀ r : Fin 4, parentDY (r + 1) = parentDX r := by decide

theorem growth_of_turn {g : ℤ → ℤ → Tile} {k : ℕ} {r : Fin 4}
    (h : Growth (turnPlane g) k (r + 1)) : Growth g k r := by
  intro x y hs
  obtain ⟨s, hp⟩ := h (-y) x hs.turn
  have hq := hp.unturn
  simp only [parentDX_turn, parentDY_turn] at hq
  refine ⟨s + 1 + 1 + 1, ?_⟩
  convert hq using 1
  ring

/-- It suffices to prove rotation-zero growth uniformly for geometric planes. -/
theorem growth_all_of_zero (k : ℕ)
    (hz : ∀ g : ℤ → ℤ → Tile, GeometricPlane g →
      (∀ x y, (g x y).val < 40) → Growth g k 0)
    {g : ℤ → ℤ → Tile} (hg : GeometricPlane g) (hi : ∀ x y, (g x y).val < 40)
    (r : Fin 4) : Growth g k r := by
  have hi1 := turnPlane_interior hi
  have hg1 := hg.turn hi
  have hi2 := turnPlane_interior hi1
  have hg2 := hg1.turn hi1
  have hi3 := turnPlane_interior hi2
  have hg3 := hg2.turn hi2
  fin_cases r
  · exact hz g hg hi
  · apply growth_of_turn (r := 1)
    apply growth_of_turn (r := 2)
    apply growth_of_turn (r := 3)
    exact hz _ hg3 hi3
  · apply growth_of_turn (r := 2)
    apply growth_of_turn (r := 3)
    exact hz _ hg2 hi2
  · apply growth_of_turn (r := 3)
    exact hz _ hg1 hi1

end PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles.CrossSkeleton
