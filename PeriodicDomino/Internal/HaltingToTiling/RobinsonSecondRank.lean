module

/-
Local second-rank geometry. Outward-facing first-rank children around a clipped
cross are distinguished from the inward first-parent stencil. No all-rank
hierarchy or global phase alignment is assumed.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonLocalCoarsening

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
/-- The complete ring is needed: either of its two upper side fragments alone
still admits the wrong orientation at the opposite corner. -/
private theorem outward_ring : ∀ (r : Fin 4) (axis : Fin 2),
    ∀ b : Tile, b.val < 40 → Horizontal 10 b → Vertical b (clippedCross r axis) →
    ∀ d : Tile, d.val < 40 → Vertical 10 d → Horizontal d (clippedCross r axis) →
    ∀ c : Tile, (data c).bump = true → Horizontal b c →
    ∀ f : Tile, f.val < 40 → Vertical c f → Horizontal (clippedCross r axis) f →
    ∀ gg : Tile, (data gg).bump = true → Vertical d gg →
    ∀ h : Tile, h.val < 40 → Horizontal gg h → Vertical (clippedCross r axis) h →
    ∀ i : Tile, (data i).bump = true → Vertical f i → Horizontal h i →
    (c = 14 ∨ c = 15) ∧ (gg = 6 ∨ gg = 7) ∧ (i = 2 ∨ i = 3) := by decide

/-- With a clipped center, a northwest cross pointing northwest forces the
other three diagonal bumps to point OUTWARD, seeding the adjacent parent groups. -/
theorem outward_crosses {g : Fin 3 → Fin 3 → Tile}
    (hi : ∀ x y, (g x y).val < 40) (hg : GeometricPatch3 g)
    (hseed : g 0 0 = 10 ∨ g 0 0 = 11)
    (hcenter : ∃ (r : Fin 4) (axis : Fin 2), g 1 1 = clippedCross r axis) :
    (g 2 0 = 14 ∨ g 2 0 = 15) ∧ (g 0 2 = 6 ∨ g 0 2 = 7) ∧
    (g 2 2 = 2 ∨ g 2 2 = 3) := by
  obtain ⟨r, axis, he⟩ := hcenter
  have hnw : GeometricSquare (g 0 0) (g 1 0) (g 0 1) (g 1 1) := hg 0 0
  have hne : GeometricSquare (g 1 0) (g 2 0) (g 1 1) (g 2 1) := hg 1 0
  have hsw : GeometricSquare (g 0 1) (g 1 1) (g 0 2) (g 1 2) := hg 0 1
  have hse : GeometricSquare (g 1 1) (g 2 1) (g 1 2) (g 2 2) := hg 1 1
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
  have hn : Horizontal 10 (g 1 0) := by
    have h := hnw.1
    rcases hseed with hseed | hseed <;> rw [hseed] at h <;> exact h
  have hw : Vertical 10 (g 0 1) := by
    have h := hnw.2.1
    rcases hseed with hseed | hseed <;> rw [hseed] at h <;> exact h
  exact outward_ring r axis (g 1 0) (hi 1 0) hn (he ▸ hnw.2.2.2.1)
    (g 0 1) (hi 0 1) hw (he ▸ hnw.2.2.1)
    (g 2 0) hcB hne.1 (g 2 1) (hi 2 1) hne.2.2.2.1 (he ▸ hne.2.2.1)
    (g 0 2) hgB hsw.2.1 (g 1 2) (hi 1 2) hsw.2.2.1 (he ▸ hsw.2.2.2.1)
    (g 2 2) hiB hse.2.2.2.1 hse.2.2.1

/-- A 3×3 subwindow of a 7×7 patch, with its actual finite coordinates. -/
def block3 (g : Fin 7 → Fin 7 → Tile) (x y : Fin 5) : Fin 3 → Fin 3 → Tile :=
  subpatch g x.val y.val (by omega) (by omega)

theorem block3_geometric {g : Fin 7 → Fin 7 → Tile} (hg : GeometricPatch g) (x y : Fin 5) :
    GeometricPatch3 (block3 g x y) :=
  hg.restrict x.val y.val (by omega) (by omega)

/-- The inward corner and outward central ring force all four first-parent
blocks inside the 7×7 window. No alignment outside this window is claimed. -/
theorem rank_one_quadrants {g : Fin 7 → Fin 7 → Tile}
    (hi : ∀ x y, (g x y).val < 40) (hg : GeometricPatch g)
    (hseed : g 0 0 = 2 ∨ g 0 0 = 3) (hzero : g 1 1 = 0 ∨ g 1 1 = 1) :
    (∃ (r : Fin 4) (axis : Fin 2), g 3 3 = clippedCross r axis) ∧
    MacroCross3 (block3 g 0 0) ∧ MacroCross3 (block3 g 4 0) ∧
    MacroCross3 (block3 g 0 4) ∧ MacroCross3 (block3 g 4 4) := by
  have hnw := macro_cross3_nw (g := block3 g 0 0) (fun x y => hi _ _)
    (block3_geometric hg 0 0) hseed
  have hcenter := inward_rank_one_of_seed
    (g := subpatch g 0 0 (k := 3) (by decide) (by decide))
    (fun x y => hi _ _) (hg.restrict 0 0 (by decide) (by decide)) hseed hzero
  change ∃ (r : Fin 4) (axis : Fin 2), g 3 3 = clippedCross r axis at hcenter
  have hout := outward_crosses (g := block3 g 2 2) (fun x y => hi _ _)
    (block3_geometric hg 2 2) hnw.2.2.2.1 hcenter
  have hne := macro_cross3_sw (g := block3 g 4 0) (fun x y => hi _ _)
    (block3_geometric hg 4 0) hout.1
  have hsw := macro_cross3_ne (g := block3 g 0 4) (fun x y => hi _ _)
    (block3_geometric hg 0 4) hout.2.1
  have hse := macro_cross3_nw (g := block3 g 4 4) (fun x y => hi _ _)
    (block3_geometric hg 4 4) hout.2.2
  exact ⟨hcenter, hnw, hne, hsw, hse⟩

theorem quadrant_even_crosses {g : Fin 7 → Fin 7 → Tile}
    (hnw : MacroCross3 (block3 g 0 0)) (hne : MacroCross3 (block3 g 4 0))
    (hsw : MacroCross3 (block3 g 0 4)) (hse : MacroCross3 (block3 g 4 4)) :
    ∀ x y : Fin 4, IsCross (g (even7 x) (even7 y)) := by
  have a := hnw.corner_crosses
  have b := hne.corner_crosses
  have c := hsw.corner_crosses
  have d := hse.corner_crosses
  intro x y
  fin_cases x <;> fin_cases y
  · exact a.1
  · exact a.2.2.1
  · exact c.1
  · exact c.2.2.1
  · exact a.2.1
  · exact a.2.2.2
  · exact c.2.1
  · exact c.2.2.2
  · exact b.1
  · exact b.2.2.1
  · exact d.1
  · exact d.2.2.1
  · exact b.2.1
  · exact b.2.2.2
  · exact d.2.1
  · exact d.2.2.2

/-- The locally DERIVED alignment permits actual arrow contraction and bump
restoration. The resulting coarse patch obeys the original geometric rules. -/
theorem second_rank_coarse {g : Fin 7 → Fin 7 → Tile}
    (hi : ∀ x y, (g x y).val < 40) (hg : GeometricPatch g)
    (hseed : g 0 0 = 2 ∨ g 0 0 = 3) (hzero : g 1 1 = 0 ∨ g 1 1 = 1) :
    MacroCross3 (coarse7 g) ∧ MacroCross3 (block3 g 0 0) ∧ MacroCross3 (block3 g 4 0) ∧
    MacroCross3 (block3 g 0 4) ∧ MacroCross3 (block3 g 4 4) := by
  obtain ⟨hcenter, hnw, hne, hsw, hse⟩ := rank_one_quadrants hi hg hseed hzero
  have hc := quadrant_even_crosses hnw hne hsw hse
  have hb : (data (g 3 3)).bump = false := by
    obtain ⟨r, axis, he⟩ := hcenter
    rw [he]
    exact (clippedCross_properties r axis).2
  have hgeom := coarse7_geometric hg hc hnw.center_clipped.1 hne.center_clipped.1
    hsw.center_clipped.1 hse.center_clipped.1 hb
  have hstart : coarse7 g 0 0 = 2 ∨ coarse7 g 0 0 = 3 := by
    change rebump (g 1 1) = 2 ∨ rebump (g 1 1) = 3
    rcases hzero with hzero | hzero <;> rw [hzero] <;> decide
  exact ⟨macro_cross3_nw (coarse7_interior hi) hgeom hstart, hnw, hne, hsw, hse⟩

private theorem unrebump_rotation : ∀ (r : Fin 4) (t : Tile), (data t).bump = false →
    (rebump t = rebump (clippedCross r 0) ∨ rebump t = rebump (clippedCross r 1)) →
    t = clippedCross r 0 ∨ t = clippedCross r 1 := by decide

/-- Complete second-level grouping from the two genuine NW seeds. The other
three first-parent rotations and the coarse arm stencil are conclusions, not
inputs. This is a finite 7×7 result, not the arbitrary-rank induction. -/
theorem second_rank_nw {g : Fin 7 → Fin 7 → Tile}
    (hi : ∀ x y, (g x y).val < 40) (hg : GeometricPatch g)
    (hseed : g 0 0 = 2 ∨ g 0 0 = 3) (hzero : g 1 1 = 0 ∨ g 1 1 = 1) :
    MacroCross3 (block3 g 0 0) ∧ MacroCross3 (block3 g 4 0) ∧
    MacroCross3 (block3 g 0 4) ∧ MacroCross3 (block3 g 4 4) ∧
    (g 5 1 = 4 ∨ g 5 1 = 5) ∧ (g 1 5 = 12 ∨ g 1 5 = 13) ∧
    (g 5 5 = 8 ∨ g 5 5 = 9) ∧
    ∃ (r : Fin 4) (axis : Fin 2), g 3 3 = clippedCross r axis ∧
      g 3 1 = macroNorth r ∧ g 1 3 = macroWest r ∧
      g 5 3 = macroEast r ∧ g 3 5 = macroSouth r := by
  obtain ⟨hm, hnw, hne, hsw, hse⟩ := second_rank_coarse hi hg hseed hzero
  have hne' := unrebump_rotation 1 (g 5 1) hne.center_clipped.2 hm.2.1
  have hsw' := unrebump_rotation 3 (g 1 5) hsw.center_clipped.2 hm.2.2.1
  have hse' := unrebump_rotation 2 (g 5 5) hse.center_clipped.2 hm.2.2.2.1
  obtain ⟨r, axis, he, hb, hd, hf, hh⟩ := hm.2.2.2.2
  exact ⟨hnw, hne, hsw, hse, hne', hsw', hse', r, axis, he, hb, hd, hf, hh⟩

end PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles
