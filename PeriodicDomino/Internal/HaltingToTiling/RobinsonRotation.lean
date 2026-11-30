module

/-
Clockwise rotation of interior Robinson arrow/bump geometry and all four
seed orientations of the first macro-cross grouping. No rotation invariance
of Kari's diagonal-label matching, or higher-rank hierarchy, is asserted.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonMacroCross

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles

/-- Rotate interior arrows clockwise, retaining cross bump/axis bits.
Boundary IDs are left fixed; geometric covariance below requires A₁ tiles. -/
def turnTile (t : Tile) : Tile :=
  if t.val < 16 then
    ⟨4 * ((t.val / 4 + 1) % 4) + t.val % 4, by omega⟩
  else if t.val < 40 then
    ⟨16 + 6 * (((t.val - 16) / 6 + 1) % 4) + (t.val - 16) % 6, by omega⟩
  else t

theorem turnTile_arrows : ∀ t : Tile, t.val < 40 →
    (data (turnTile t)).arrows = turn (data t).arrows := by decide

theorem turnTile_bump : ∀ t : Tile, (data (turnTile t)).bump = (data t).bump := by decide

theorem turnTile_interior : ∀ t : Tile, t.val < 40 → (turnTile t).val < 40 := by decide

theorem turnTile_four : ∀ t : Tile, turnTile (turnTile (turnTile (turnTile t))) = t := by decide

theorem horizontal_turn {a b : Tile} (ha : a.val < 40) (hb : b.val < 40)
    (h : Horizontal a b) : Vertical (turnTile a) (turnTile b) := by
  unfold Vertical
  rw [turnTile_arrows a ha, turnTile_arrows b hb]
  exact h

theorem vertical_turn {a b : Tile} (ha : a.val < 40) (hb : b.val < 40)
    (h : Vertical a b) : Horizontal (turnTile b) (turnTile a) := by
  unfold Horizontal
  rw [turnTile_arrows a ha, turnTile_arrows b hb]
  change (data a).arrows.s = dual (data b).arrows.n
  rw [h, dual_dual]

theorem GeometricSquare.turn {a b c d : Tile}
    (ha : a.val < 40) (hb : b.val < 40) (hc : c.val < 40) (hd : d.val < 40)
    (h : GeometricSquare a b c d) :
    GeometricSquare (turnTile c) (turnTile a) (turnTile d) (turnTile b) := by
  refine ⟨vertical_turn ha hc h.2.1, horizontal_turn hc hd h.2.2.1,
    vertical_turn hb hd h.2.2.2.1, horizontal_turn ha hb h.1, ?_⟩
  simp only [turnTile_bump]
  have := h.2.2.2.2
  omega

/-- Rotate positions as well as tiles: (old x, old y) maps to (2-old y, old x). -/
def turnPatch3 (g : Fin 3 → Fin 3 → Tile) (x y : Fin 3) : Tile :=
  turnTile (g y x.rev)

theorem turnPatch3_interior {g : Fin 3 → Fin 3 → Tile}
    (hi : ∀ x y, (g x y).val < 40) : ∀ x y, (turnPatch3 g x y).val < 40 :=
  fun x y => turnTile_interior _ (hi y x.rev)

theorem GeometricPatch3.turn {g : Fin 3 → Fin 3 → Tile}
    (hi : ∀ x y, (g x y).val < 40) (hg : GeometricPatch3 g) :
    GeometricPatch3 (turnPatch3 g) := by
  intro x y
  have h := (hg y x.rev).turn (hi _ _) (hi _ _) (hi _ _) (hi _ _)
  have hcast : ∀ z : Fin 2, z.castSucc.rev = z.rev.succ := by decide
  have hsucc : ∀ z : Fin 2, z.succ.rev = z.rev.castSucc := by decide
  simpa only [turnPatch3, hcast, hsucc] using h

theorem turnPatch3_four (g : Fin 3 → Fin 3 → Tile) :
    turnPatch3 (turnPatch3 (turnPatch3 (turnPatch3 g))) = g := by
  funext x y
  simp only [turnPatch3, Fin.rev_rev, turnTile_four]

/-- The same physical 3×3 stencil, independent of which corner supplied its seed. -/
def MacroCross3 (g : Fin 3 → Fin 3 → Tile) : Prop :=
  (g 0 0 = 2 ∨ g 0 0 = 3) ∧
  (g 2 0 = 6 ∨ g 2 0 = 7) ∧ (g 0 2 = 14 ∨ g 0 2 = 15) ∧
  (g 2 2 = 10 ∨ g 2 2 = 11) ∧
  ∃ r : Fin 4, ∃ axis : Fin 2,
    g 1 1 = clippedCross r axis ∧
    g 1 0 = macroNorth r ∧ g 0 1 = macroWest r ∧
    g 2 1 = macroEast r ∧ g 1 2 = macroSouth r

private theorem turn_corner0 : ∀ t : Tile, (t = 2 ∨ t = 3) →
    turnTile t = 6 ∨ turnTile t = 7 := by decide
private theorem turn_corner1 : ∀ t : Tile, (t = 6 ∨ t = 7) →
    turnTile t = 10 ∨ turnTile t = 11 := by decide
private theorem turn_corner2 : ∀ t : Tile, (t = 10 ∨ t = 11) →
    turnTile t = 14 ∨ turnTile t = 15 := by decide
private theorem turn_corner3 : ∀ t : Tile, (t = 14 ∨ t = 15) →
    turnTile t = 2 ∨ turnTile t = 3 := by decide

private theorem turn_clipped : ∀ (r : Fin 4) (axis : Fin 2),
    turnTile (clippedCross r axis) = clippedCross (r + 1) axis := by decide
private theorem turn_arms : ∀ r : Fin 4,
    turnTile (macroWest r) = macroNorth (r + 1) ∧
    turnTile (macroSouth r) = macroWest (r + 1) ∧
    turnTile (macroNorth r) = macroEast (r + 1) ∧
    turnTile (macroEast r) = macroSouth (r + 1) := by decide

theorem MacroCross3.turn {g : Fin 3 → Fin 3 → Tile} (h : MacroCross3 g) :
    MacroCross3 (turnPatch3 g) := by
  obtain ⟨ha, hc, hgg, hi, r, axis, he, hb, hd, hf, hh⟩ := h
  refine ⟨turn_corner3 _ hgg, turn_corner0 _ ha, turn_corner2 _ hi, turn_corner1 _ hc,
    r + 1, axis, ?_, ?_, ?_, ?_, ?_⟩
  · change turnTile (g 1 1) = _
    rw [he, turn_clipped]
  · change turnTile (g 0 1) = _
    rw [hd]
    exact (turn_arms r).1
  · change turnTile (g 1 2) = _
    rw [hh]
    exact (turn_arms r).2.1
  · change turnTile (g 1 0) = _
    rw [hb]
    exact (turn_arms r).2.2.1
  · change turnTile (g 2 1) = _
    rw [hf]
    exact (turn_arms r).2.2.2

theorem MacroCross3.unturn {g : Fin 3 → Fin 3 → Tile} (h : MacroCross3 (turnPatch3 g)) :
    MacroCross3 g := by
  simpa only [turnPatch3_four] using h.turn.turn.turn

theorem macro_cross3_nw {g : Fin 3 → Fin 3 → Tile}
    (hi : ∀ x y, (g x y).val < 40) (hg : GeometricPatch3 g)
    (hseed : g 0 0 = 2 ∨ g 0 0 = 3) : MacroCross3 g :=
  ⟨hseed, macro_cross_nw hi hg hseed⟩

/-- A southwest seed points northeast to the same clipped parent. -/
theorem macro_cross3_sw {g : Fin 3 → Fin 3 → Tile}
    (hi : ∀ x y, (g x y).val < 40) (hg : GeometricPatch3 g)
    (hseed : g 0 2 = 14 ∨ g 0 2 = 15) : MacroCross3 g := by
  apply MacroCross3.unturn
  exact macro_cross3_nw (turnPatch3_interior hi) (hg.turn hi) (turn_corner3 _ hseed)

/-- A southeast seed points northwest. -/
theorem macro_cross3_se {g : Fin 3 → Fin 3 → Tile}
    (hi : ∀ x y, (g x y).val < 40) (hg : GeometricPatch3 g)
    (hseed : g 2 2 = 10 ∨ g 2 2 = 11) : MacroCross3 g := by
  apply MacroCross3.unturn
  exact macro_cross3_sw (turnPatch3_interior hi) (hg.turn hi) (turn_corner2 _ hseed)

/-- A northeast seed points southwest. -/
theorem macro_cross3_ne {g : Fin 3 → Fin 3 → Tile}
    (hi : ∀ x y, (g x y).val < 40) (hg : GeometricPatch3 g)
    (hseed : g 2 0 = 6 ∨ g 2 0 = 7) : MacroCross3 g := by
  apply MacroCross3.unturn
  exact macro_cross3_se (turnPatch3_interior hi) (hg.turn hi) (turn_corner1 _ hseed)

/-- Any one of the four inward-pointing seeds forces the entire same grouping. -/
theorem macro_cross3_any_seed {g : Fin 3 → Fin 3 → Tile}
    (hi : ∀ x y, (g x y).val < 40) (hg : GeometricPatch3 g)
    (hseed : (g 0 0 = 2 ∨ g 0 0 = 3) ∨ (g 2 0 = 6 ∨ g 2 0 = 7) ∨
      (g 2 2 = 10 ∨ g 2 2 = 11) ∨ (g 0 2 = 14 ∨ g 0 2 = 15)) : MacroCross3 g := by
  rcases hseed with h | h | h | h
  · exact macro_cross3_nw hi hg h
  · exact macro_cross3_ne hi hg h
  · exact macro_cross3_se hi hg h
  · exact macro_cross3_sw hi hg h

end PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles
