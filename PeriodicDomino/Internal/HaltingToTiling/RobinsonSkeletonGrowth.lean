module

/-
Genuine arbitrary-rank sibling growth from interior cardinal/bump matching.
The induction uses growth only at strictly smaller ranks. Its local coarse
rings have derived edges and coverage; no global phase lattice is assumed.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonCoarseRing
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonSkeletonRotation

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles.CrossSkeleton

/-- The three new quadrants, before their root rotations have been classified. -/
def Siblings (g : ℤ → ℤ → Tile) (k : ℕ) (x y : ℤ) : Prop :=
  (∃ r : Fin 4, SeededSkeleton g k r (x + (radius k + 1 : ℕ)) (y - (radius k + 1 : ℕ))) ∧
  (∃ r : Fin 4, SeededSkeleton g k r (x + (radius k + 1 : ℕ)) (y + (radius k + 1 : ℕ))) ∧
  (∃ r : Fin 4, SeededSkeleton g k r (x - (radius k + 1 : ℕ)) (y + (radius k + 1 : ℕ)))

/-- Start the outward ring from the genuine southeast extreme leaf. -/
theorem siblings_zero {g : ℤ → ℤ → Tile} (hg : GeometricPlane g)
    (hi : ∀ u v, (g u v).val < 40) (x y : ℤ)
    (hnw : SeededSkeleton g 0 2 (x - 1) (y - 1))
    (hc : ∃ (r : Fin 4) (axis : Fin 2), g x y = clippedCross r axis) :
    Siblings g 0 x y := by
  have hseed : window (n := 2) g (x - 1) (y - 1) 0 0 = 10 ∨
      window (n := 2) g (x - 1) (y - 1) 0 0 = 11 := by
    simpa [window, Fin.ext_iff, BumpedAt] using hnw.zero_kind
  have hcenter : ∃ (r : Fin 4) (axis : Fin 2),
      window (n := 2) g (x - 1) (y - 1) 1 1 = clippedCross r axis := by
    simpa [window] using hc
  have hout := outward_crosses (g := window (n := 2) g (x - 1) (y - 1))
    (fun i j => hi _ _) (hg.window 2 (x - 1) (y - 1)) hseed hcenter
  have hNE : BumpedAt 3 (window (n := 2) g (x - 1) (y - 1) 2 0) :=
    hout.1.imp (fun he => congrArg Fin.val he) (fun he => congrArg Fin.val he)
  have hSE : BumpedAt 0 (window (n := 2) g (x - 1) (y - 1) 2 2) :=
    hout.2.2.imp (fun he => congrArg Fin.val he) (fun he => congrArg Fin.val he)
  have hSW : BumpedAt 1 (window (n := 2) g (x - 1) (y - 1) 0 2) :=
    hout.2.1.imp (fun he => congrArg Fin.val he) (fun he => congrArg Fin.val he)
  refine ⟨⟨3, seeded_zero_of_kind 3 ?_⟩, ⟨0, seeded_zero_of_kind 0 ?_⟩,
    ⟨1, seeded_zero_of_kind 1 ?_⟩⟩
  · simpa [window, radius, sub_eq_add_neg, add_assoc] using hNE
  · simpa [window, radius, sub_eq_add_neg, add_assoc] using hSE
  · simpa [window, radius, sub_eq_add_neg, add_assoc] using hSW

/-- Intermediate NW rotation two forces the other roots outward. Only the
supplied lower-rank growth is used to extend those three actual skeletons. -/
theorem siblings_step {g : ℤ → ℤ → Tile} (hg : CardinalPlane g)
    (hi : ∀ u v, (g u v).val < 40) (j : ℕ) (x y : ℤ)
    (hgrow : ∀ r : Fin 4, Growth g j r)
    (hnw : SeededSkeleton g j 2 (x - (radius j + 1 : ℕ)) (y - (radius j + 1 : ℕ)))
    (hs : Siblings g j x y)
    (hc : ∃ (r : Fin 4) (axis : Fin 2), g x y = clippedCross r axis) :
    Siblings g (j + 1) x y := by
  obtain ⟨⟨r1, hne⟩, ⟨r2, hse⟩, ⟨r3, hsw⟩⟩ := hs
  obtain ⟨rfl, rfl, rfl⟩ := ring_outward hg hi j x y
    hnw.skeleton hne.skeleton hse.skeleton hsw.skeleton hc
  obtain ⟨s1, qne⟩ := hgrow 3 _ _ hne
  obtain ⟨s2, qse⟩ := hgrow 0 _ _ hse
  obtain ⟨s3, qsw⟩ := hgrow 1 _ _ hsw
  refine ⟨⟨s1, ?_⟩, ⟨s2, ?_⟩, ⟨s3, ?_⟩⟩
  · simp only [show parentDX 3 = 1 by decide, show parentDY 3 = -1 by decide,
      mul_one, mul_neg_one] at qne
    convert qne using 1 <;> simp only [radius] <;> omega
  · convert qse using 1 <;> simp only [parentDX, parentDY, radius] <;> norm_num <;> omega
  · convert qsw using 1 <;> simp only [parentDX, parentDY, radius] <;> norm_num <;> omega

theorem growth_zero_base {g : ℤ → ℤ → Tile} (hg : GeometricPlane g)
    (hi : ∀ u v, (g u v).val < 40) : Growth g 0 0 := by
  intro x y hs
  have hseed : window (n := 2) g x y 0 0 = 2 ∨ window (n := 2) g x y 0 0 = 3 := by
    simpa [window, BumpedAt, Fin.ext_iff] using hs.zero_kind
  have hm := macro_cross3_nw (g := window (n := 2) g x y)
    (fun i j => hi _ _) (hg.window 2 x y) hseed
  refine ⟨crossRotation (g (x + 1) (y + 1)), ?_⟩
  simpa [radius, parentDX, parentDY] using macro_seeded x y hm

/-- The positive-rank step: known southeast descendants supply the NW member
at each intermediate scale. At the final scale the original NW root is zero,
so the very same ring argument forces inward rather than outward siblings. -/
theorem growth_zero_succ {g : ℤ → ℤ → Tile} (hg : GeometricPlane g)
    (hi : ∀ u v, (g u v).val < 40) (k : ℕ)
    (hsmall : ∀ j : ℕ, j < k + 1 → ∀ r : Fin 4, Growth g j r) : Growth g (k + 1) 0 := by
  intro x y h
  let X : ℤ := x + radius (k + 1) + 1
  let Y : ℤ := y + radius (k + 1) + 1
  have hc : ∃ (r : Fin 4) (axis : Fin 2), g X Y = clippedCross r axis :=
    h.inward_clipped hg hi
  have hnw (j : ℕ) (hj : j < k + 1) :
      SeededSkeleton g j 2 (X - (radius j + 1 : ℕ)) (Y - (radius j + 1 : ℕ)) := by
    convert h.se_descendant j hj using 1 <;> dsimp [X, Y] <;> omega
  have hsibs (j : ℕ) : j ≤ k + 1 → Siblings g j X Y := by
    induction j with
    | zero =>
      intro _
      exact siblings_zero hg hi X Y (hnw 0 (by omega)) hc
    | succ j ih =>
      intro hj
      exact siblings_step hg.cardinal hi j X Y (hsmall j (by omega))
        (hnw j (by omega)) (ih (by omega)) hc
  obtain ⟨⟨r1, hne⟩, ⟨r2, hse⟩, ⟨r3, hsw⟩⟩ := hsibs (k + 1) (by omega)
  have hNW : SeededSkeleton g (k + 1) 0
      (X - (radius (k + 1) + 1 : ℕ)) (Y - (radius (k + 1) + 1 : ℕ)) := by
    convert h using 1 <;> dsimp [X, Y] <;> omega
  have hcb : (data (g X Y)).bump = false := by
    obtain ⟨r, axis, he⟩ := hc
    rw [he]
    exact (clippedCross_properties r axis).2
  obtain ⟨rfl, rfl, rfl⟩ := ring_inward hg.cardinal hi (k + 1) X Y
    hNW.skeleton hne.skeleton hse.skeleton hsw.skeleton hcb
  have hcross : IsCross (g X Y) := by
    obtain ⟨r, axis, he⟩ := hc
    rw [he]
    exact (clippedCross_properties r axis).1
  have hp : SeededSkeleton g (k + 1 + 1) (crossRotation (g X Y)) X Y :=
    ⟨⟨hcross, rfl, hNW.skeleton, hne.skeleton, hse.skeleton, hsw.skeleton⟩,
      ⟨hNW.leaves, hne.leaves, hse.leaves, hsw.leaves⟩⟩
  refine ⟨crossRotation (g X Y), ?_⟩
  simpa [X, Y, parentDX, parentDY, Nat.cast_add, add_assoc] using hp

/-- Every genuinely bumped-leaf skeleton grows to the next rank, in every
orientation. Geometry, clipping, siblings, and their rotations are derived. -/
theorem growth (k : ℕ) {g : ℤ → ℤ → Tile} (hg : GeometricPlane g)
    (hi : ∀ x y, (g x y).val < 40) (r : Fin 4) : Growth g k r := by
  induction k using Nat.strong_induction_on generalizing g r with
  | h k ih =>
    apply growth_all_of_zero k ?_ hg hi r
    intro f hf hfi
    cases k with
    | zero => exact growth_zero_base hf hfi
    | succ k => exact growth_zero_succ hf hfi k (fun j hj s => ih j hj hf hfi s)

end PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles.CrossSkeleton
