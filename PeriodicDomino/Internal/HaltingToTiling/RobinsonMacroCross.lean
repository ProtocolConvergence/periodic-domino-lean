module

/-
Rotation-directed first-level Robinson macro-cross grouping. This uses the
actual arrow and protruding-corner rules, but not Kari's diagonal H/V labels.
It is the local base case; RobinsonSkeletonGrowth proves arbitrary-rank growth.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonContraction

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles

/-- All FOUR cardinal edges and the shared vertex's geometric constraint.
Unlike `Matches`, this includes the top and left edges of the square. -/
def GeometricSquare (a b c d : Tile) : Prop :=
  Horizontal a b ∧ Vertical a c ∧ Horizontal c d ∧ Vertical b d ∧
  (data a).bump.toNat + (data b).bump.toNat +
    (data c).bump.toNat + (data d).bump.toNat = 1

instance (a b c d : Tile) : Decidable (GeometricSquare a b c d) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The actual full plane rules supply these four edges; none is assumed away. -/
theorem Plane.geometricSquare {g : ℤ → ℤ → Tile} (hg : Plane g) (x y : ℤ) :
    GeometricSquare (g x y) (g (x + 1) y) (g x (y + 1)) (g (x + 1) (y + 1)) :=
  ⟨(hg.arrowPlane x y).1, (hg.arrowPlane x y).2.1,
    (hg x y).2.1, (hg x y).1, (hg x y).2.2.2⟩

/-- A clipped cross with rotation `r` and arbitrary Kari axis label. -/
def clippedCross (r : Fin 4) (axis : Fin 2) : Tile := ⟨4 * r.val + axis.val, by omega⟩

def macroNorth (r : Fin 4) : Tile := ![19, 19, 21, 20] r
def macroWest (r : Fin 4) : Tile := ![37, 39, 38, 37] r
def macroEast (r : Fin 4) : Tile := ![26, 25, 25, 27] r
def macroSouth (r : Fin 4) : Tile := ![33, 32, 31, 31] r

theorem clippedCross_properties : ∀ (r : Fin 4) (axis : Fin 2),
    IsCross (clippedCross r axis) ∧ (data (clippedCross r axis)).bump = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- A bumped NW cross aimed southeast already forces its parent in one square.
The arms are not yet uniquely fixed: completing the surrounding patch matters. -/
theorem inward_nw_cross : ∀ a : Tile, (a = 2 ∨ a = 3) →
    ∀ b : Tile, b.val < 40 → Horizontal a b →
    ∀ c : Tile, c.val < 40 → Vertical a c →
    ∀ d : Tile, d.val < 40 → GeometricSquare a b c d →
    ∃ r : Fin 4, ∃ axis : Fin 2, d = clippedCross r axis := by decide

set_option maxRecDepth 8192 in
theorem cross_neighbor_bump : ∀ a : Tile, IsCross a → ∀ b : Tile,
    (Horizontal a b ∨ Horizontal b a ∨ Vertical a b ∨ Vertical b a) →
    (data b).bump = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem top_arc : ∀ (r : Fin 4) (axis : Fin 2),
    ∀ a : Tile, (a = 2 ∨ a = 3) → ∀ b : Tile, b.val < 40 →
    Horizontal a b → Vertical b (clippedCross r axis) →
    ∀ c : Tile, (data c).bump = true → Horizontal b c →
    (c = 6 ∨ c = 7) ∧ b = macroNorth r := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem left_arc : ∀ (r : Fin 4) (axis : Fin 2),
    ∀ a : Tile, (a = 2 ∨ a = 3) → ∀ d : Tile, d.val < 40 →
    Vertical a d → Horizontal d (clippedCross r axis) →
    ∀ g : Tile, (data g).bump = true → Vertical d g →
    (g = 14 ∨ g = 15) ∧ d = macroWest r := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem right_arc : ∀ (r : Fin 4) (axis : Fin 2),
    ∀ c : Tile, (c = 6 ∨ c = 7) → ∀ f : Tile, f.val < 40 →
    Vertical c f → Horizontal (clippedCross r axis) f →
    ∀ i : Tile, (data i).bump = true → Vertical f i →
    (i = 10 ∨ i = 11) ∧ f = macroEast r := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem bottom_arc : ∀ (r : Fin 4) (axis : Fin 2),
    ∀ g : Tile, (g = 14 ∨ g = 15) → ∀ h : Tile, h.val < 40 →
    Horizontal g h → Vertical (clippedCross r axis) h →
    ∀ i : Tile, (data i).bump = true → Horizontal h i →
    h = macroSouth r := by decide

/-- Four overlapping squares, with no wraparound or implicit plane extension. -/
def GeometricPatch3 (g : Fin 3 → Fin 3 → Tile) : Prop := ∀ x y : Fin 2,
  GeometricSquare (g x.castSucc y.castSucc) (g x.succ y.castSucc)
    (g x.castSucc y.succ) (g x.succ y.succ)

def window3 (g : ℤ → ℤ → Tile) (x y : ℤ) (u v : Fin 3) : Tile :=
  g (x + u.val) (y + v.val)

theorem Plane.geometricPatch3 {g : ℤ → ℤ → Tile} (hg : Plane g) (x y : ℤ) :
    GeometricPatch3 (window3 g x y) := by
  intro u v
  simpa only [window3, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_assoc]
    using hg.geometricSquare (x + u.val) (y + v.val)

/-- Exact first-level macro-cross grouping. The corner rotations all point at
the same clipped parent; its rotation determines all four intervening arms.
The cross-axis bits are not prescribed by this label-forgetting theorem. -/
theorem macro_cross_nw {g : Fin 3 → Fin 3 → Tile}
    (hi : ∀ x y, (g x y).val < 40) (hg : GeometricPatch3 g)
    (hseed : g 0 0 = 2 ∨ g 0 0 = 3) :
    (g 2 0 = 6 ∨ g 2 0 = 7) ∧ (g 0 2 = 14 ∨ g 0 2 = 15) ∧
    (g 2 2 = 10 ∨ g 2 2 = 11) ∧
    ∃ r : Fin 4, ∃ axis : Fin 2,
      g 1 1 = clippedCross r axis ∧
      g 1 0 = macroNorth r ∧ g 0 1 = macroWest r ∧
      g 2 1 = macroEast r ∧ g 1 2 = macroSouth r := by
  have hnw : GeometricSquare (g 0 0) (g 1 0) (g 0 1) (g 1 1) := hg 0 0
  have hne : GeometricSquare (g 1 0) (g 2 0) (g 1 1) (g 2 1) := hg 1 0
  have hsw : GeometricSquare (g 0 1) (g 1 1) (g 0 2) (g 1 2) := hg 0 1
  have hse : GeometricSquare (g 1 1) (g 2 1) (g 1 2) (g 2 2) := hg 1 1
  obtain ⟨r, axis, he⟩ := inward_nw_cross (g 0 0) hseed
    (g 1 0) (hi 1 0) hnw.1 (g 0 1) (hi 0 1) hnw.2.1 (g 1 1) (hi 1 1) hnw
  have hcross : IsCross (g 1 1) := he ▸ (clippedCross_properties r axis).1
  have heB : (data (g 1 1)).bump = false := he ▸ (clippedCross_properties r axis).2
  have hbB := cross_neighbor_bump (g 1 1) hcross (g 1 0) (Or.inr (Or.inr (Or.inr hnw.2.2.2.1)))
  have hdB := cross_neighbor_bump (g 1 1) hcross (g 0 1) (Or.inr (Or.inl hnw.2.2.1))
  have hfB := cross_neighbor_bump (g 1 1) hcross (g 2 1) (Or.inl hne.2.2.1)
  have hhB := cross_neighbor_bump (g 1 1) hcross (g 1 2) (Or.inr (Or.inr (Or.inl hsw.2.2.2.1)))
  have hcB : (data (g 2 0)).bump = true := by
    have h := hne.2.2.2.2
    rw [hbB, heB, hfB] at h
    cases hbit : (data (g 2 0)).bump <;> simp_all
  have hgB : (data (g 0 2)).bump = true := by
    have h := hsw.2.2.2.2
    rw [hdB, heB, hhB] at h
    cases hbit : (data (g 0 2)).bump <;> simp_all
  have hiB : (data (g 2 2)).bump = true := by
    have h := hse.2.2.2.2
    rw [heB, hfB, hhB] at h
    cases hbit : (data (g 2 2)).bump <;> simp_all
  obtain ⟨hc, hb⟩ := top_arc r axis (g 0 0) hseed (g 1 0) (hi 1 0) hnw.1
    (he ▸ hnw.2.2.2.1) (g 2 0) hcB hne.1
  obtain ⟨hgg, hd⟩ := left_arc r axis (g 0 0) hseed (g 0 1) (hi 0 1) hnw.2.1
    (he ▸ hnw.2.2.1) (g 0 2) hgB hsw.2.1
  obtain ⟨hii, hf⟩ := right_arc r axis (g 2 0) hc (g 2 1) (hi 2 1) hne.2.2.2.1
    (he ▸ hne.2.2.1) (g 2 2) hiB hse.2.2.2.1
  have hh := bottom_arc r axis (g 0 2) hgg (g 1 2) (hi 1 2) hsw.2.2.1
    (he ▸ hsw.2.2.2.1) (g 2 2) hiB hse.2.2.1
  exact ⟨hc, hgg, hii, r, axis, he, hb, hd, hf, hh⟩

end PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles
