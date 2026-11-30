module

/-
Actual bumped leaves for the recursive cross geometry. This strengthens the
conditional skeleton only by a checkable property of its leaf tiles; it does
not assert larger skeleton existence or assume any sibling-growth theorem.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonSkeletonSeeds

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles.CrossSkeleton

/-- All four cardinal edges and exact-one coverage on every actual square.
Kari diagonal labels are not needed for the geometric growth argument. -/
def GeometricPlane (g : ℤ → ℤ → Tile) : Prop := ∀ x y,
  GeometricSquare (g x y) (g (x + 1) y) (g x (y + 1)) (g (x + 1) (y + 1))

theorem geometric_of_plane {g : ℤ → ℤ → Tile} (hg : Plane g) : GeometricPlane g :=
  hg.geometricSquare

theorem GeometricPlane.cardinal {g : ℤ → ℤ → Tile} (hg : GeometricPlane g) : CardinalPlane g :=
  ⟨fun x y => (hg x y).1, fun x y => (hg x y).2.1⟩

theorem GeometricPlane.window {g : ℤ → ℤ → Tile} (hg : GeometricPlane g)
    (n : ℕ) (x y : ℤ) : GeometricPatch (window (n := n) g x y) := by
  intro i j
  simpa only [CrossSkeleton.window, Fin.val_castSucc, Fin.val_succ,
    Nat.cast_add, Nat.cast_one, add_assoc] using hg (x + i.val) (y + j.val)

/-- This is a recursive property of actual fine-scale leaves, not a supplied
new-scale bump rule. Internal cross bump bits are unrestricted. -/
def BumpedLeaves (g : ℤ → ℤ → Tile) : ℕ → ℤ → ℤ → Prop
  | 0, x, y => Bumped (g x y)
  | k + 1, x, y =>
      BumpedLeaves g k (x - (radius k + 1 : ℕ)) (y - (radius k + 1 : ℕ)) ∧
      BumpedLeaves g k (x + (radius k + 1 : ℕ)) (y - (radius k + 1 : ℕ)) ∧
      BumpedLeaves g k (x + (radius k + 1 : ℕ)) (y + (radius k + 1 : ℕ)) ∧
      BumpedLeaves g k (x - (radius k + 1 : ℕ)) (y + (radius k + 1 : ℕ))

structure SeededSkeleton (g : ℤ → ℤ → Tile) (k : ℕ) (r : Fin 4) (x y : ℤ) : Prop where
  skeleton : Skeleton g k r x y
  leaves : BumpedLeaves g k x y

theorem SeededSkeleton.nw {g : ℤ → ℤ → Tile} {k : ℕ} {r : Fin 4} {x y : ℤ}
    (h : SeededSkeleton g (k + 1) r x y) :
    SeededSkeleton g k 0 (x - (radius k + 1 : ℕ)) (y - (radius k + 1 : ℕ)) :=
  ⟨h.skeleton.2.2.1, h.leaves.1⟩

theorem SeededSkeleton.ne {g : ℤ → ℤ → Tile} {k : ℕ} {r : Fin 4} {x y : ℤ}
    (h : SeededSkeleton g (k + 1) r x y) :
    SeededSkeleton g k 1 (x + (radius k + 1 : ℕ)) (y - (radius k + 1 : ℕ)) :=
  ⟨h.skeleton.2.2.2.1, h.leaves.2.1⟩

theorem SeededSkeleton.se {g : ℤ → ℤ → Tile} {k : ℕ} {r : Fin 4} {x y : ℤ}
    (h : SeededSkeleton g (k + 1) r x y) :
    SeededSkeleton g k 2 (x + (radius k + 1 : ℕ)) (y + (radius k + 1 : ℕ)) :=
  ⟨h.skeleton.2.2.2.2.1, h.leaves.2.2.1⟩

theorem SeededSkeleton.sw {g : ℤ → ℤ → Tile} {k : ℕ} {r : Fin 4} {x y : ℤ}
    (h : SeededSkeleton g (k + 1) r x y) :
    SeededSkeleton g k 3 (x - (radius k + 1 : ℕ)) (y + (radius k + 1 : ℕ)) :=
  ⟨h.skeleton.2.2.2.2.2, h.leaves.2.2.2⟩

theorem SeededSkeleton.zero_kind {g : ℤ → ℤ → Tile} {r : Fin 4} {x y : ℤ}
    (h : SeededSkeleton g 0 r x y) : BumpedAt r (g x y) := by
  have hk := bumped_rotation (g x y) h.leaves
  rwa [h.skeleton.2] at hk

/-- The four extreme fine leaves have the actual inward-pointing bump classes,
regardless of the root rotation or the depth of the skeleton. -/
theorem SeededSkeleton.corners {g : ℤ → ℤ → Tile} {k : ℕ} {r : Fin 4} {x y : ℤ}
    (h : SeededSkeleton g (k + 1) r x y) :
    BumpedAt 0 (g (x - radius (k + 1)) (y - radius (k + 1))) ∧
    BumpedAt 1 (g (x + radius (k + 1)) (y - radius (k + 1))) ∧
    BumpedAt 2 (g (x + radius (k + 1)) (y + radius (k + 1))) ∧
    BumpedAt 3 (g (x - radius (k + 1)) (y + radius (k + 1))) := by
  induction k generalizing r x y with
  | zero => exact ⟨h.nw.zero_kind, h.ne.zero_kind, h.se.zero_kind, h.sw.zero_kind⟩
  | succ k ih =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert (ih h.nw).1 using 1
      congr 1 <;> simp only [radius] <;> omega
    · convert (ih h.ne).2.1 using 1
      congr 1 <;> simp only [radius] <;> omega
    · convert (ih h.se).2.2.1 using 1
      congr 1 <;> simp only [radius] <;> omega
    · convert (ih h.sw).2.2.2 using 1
      congr 1 <;> simp only [radius] <;> omega

/-- Every strictly lower southeast descendant has rotation two; at the
original rank the root retains its own rotation instead. -/
theorem SeededSkeleton.se_descendant {g : ℤ → ℤ → Tile} {k : ℕ} {r : Fin 4} {x y : ℤ}
    (h : SeededSkeleton g k r x y) (j : ℕ) (hj : j < k) :
    SeededSkeleton g j 2 (x + radius k - radius j) (y + radius k - radius j) := by
  induction k generalizing r x y with
  | zero => omega
  | succ k ih =>
    by_cases he : j = k
    · subst j
      convert h.se using 1 <;> simp only [radius] <;> omega
    · have hjk : j < k := by omega
      convert ih h.se hjk using 1 <;> simp only [radius] <;> omega

private theorem bumped_cross : ∀ t : Tile, Bumped t → IsCross t := by decide

theorem seeded_zero {g : ℤ → ℤ → Tile} {x y : ℤ} (h : Bumped (g x y)) :
    SeededSkeleton g 0 (crossRotation (g x y)) x y :=
  ⟨⟨bumped_cross _ h, rfl⟩, h⟩

theorem seeded_zero_of_kind {g : ℤ → ℤ → Tile} {x y : ℤ} (r : Fin 4)
    (h : BumpedAt r (g x y)) : SeededSkeleton g 0 r x y := by
  obtain ⟨hb, hr⟩ := bumpedAt_properties r _ h
  simpa only [hr] using seeded_zero hb

/-- Actual first macro stencils preserve the bump bits required by growth. -/
theorem macro_seeded {g : ℤ → ℤ → Tile} (x y : ℤ) (hm : MacroCross3 (window g x y)) :
    SeededSkeleton g 1 (crossRotation (g (x + 1) (y + 1))) (x + 1) (y + 1) := by
  refine ⟨macro_skeleton x y _ hm rfl, ?_⟩
  have h0 := (bumpedAt_properties 0 _ (hm.corner 0)).1
  have h1 := (bumpedAt_properties 1 _ (hm.corner 1)).1
  have h2 := (bumpedAt_properties 2 _ (hm.corner 2)).1
  have h3 := (bumpedAt_properties 3 _ (hm.corner 3)).1
  have hh := And.intro h0 (And.intro h1 (And.intro h2 h3))
  simpa [BumpedLeaves, radius, window, cornerX, cornerY, add_assoc] using hh

private theorem clipped_of_cross : ∀ t : Tile, IsCross t → (data t).bump = false →
    ∃ (r : Fin 4) (axis : Fin 2), t = clippedCross r axis := by decide

/-- The genuine extreme bump clips the next inward root. This uses the fine
coverage equation, not an assumed bump predicate on parent images. -/
theorem SeededSkeleton.inward_clipped {g : ℤ → ℤ → Tile} (hg : GeometricPlane g)
    (hi : ∀ u v, (g u v).val < 40)
    {k : ℕ} {x y : ℤ} (h : SeededSkeleton g (k + 1) 0 x y) :
    ∃ (r : Fin 4) (axis : Fin 2),
      g (x + radius (k + 1) + 1) (y + radius (k + 1) + 1) = clippedCross r axis := by
  have hc := h.skeleton.inward_cross hg.cardinal hi
  have hb := (bumpedAt_properties 2 _ h.corners.2.2.1).1
  have hq := (hg (x + radius (k + 1)) (y + radius (k + 1))).2.2.2.2
  change (data (g (x + radius (k + 1)) (y + radius (k + 1)))).bump = true at hb
  rw [hb] at hq
  apply clipped_of_cross _ hc
  cases he : (data (g (x + radius (k + 1) + 1) (y + radius (k + 1) + 1))).bump with
  | false => rfl
  | true => simp only [he, Bool.toNat_true] at hq; omega

end PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles.CrossSkeleton
