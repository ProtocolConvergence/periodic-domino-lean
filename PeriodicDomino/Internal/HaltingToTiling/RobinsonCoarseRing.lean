module

/-
A scale-parametric nine-sample geometric ring. Four actual child skeletons
supply its edges even when their root orientations are arbitrary. Only the four
known corner crosses are rebumped; coarse matching and coverage are conclusions.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonSeededSkeleton

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles.CrossSkeleton

theorem Skeleton.rotation {g : ℤ → ℤ → Tile} {k : ℕ} {r : Fin 4} {x y : ℤ}
    (h : Skeleton g k r x y) : crossRotation (g x y) = r := by
  cases k with
  | zero => exact h.2
  | succ k => exact h.2.1

/-- Contract each root-to-boundary corridor and the single edge just outside it. -/
theorem Skeleton.exit_edges {g : ℤ → ℤ → Tile} (hg : CardinalPlane g)
    {k : ℕ} {r : Fin 4} {x y : ℤ} (h : Skeleton g k r x y) :
    Horizontal (g x y) (g (x + radius k + 1) y) ∧
    Horizontal (g (x - radius k - 1) y) (g x y) ∧
    Vertical (g x y) (g x (y + radius k + 1)) ∧
    Vertical (g x (y - radius k - 1)) (g x y) := by
  have ht := h.axis_transmission hg (radius k) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Horizontal
    rw [← ht.1]
    exact hg.horizontal (x + radius k) y
  · unfold Horizontal
    rw [← ht.2.1]
    simpa [Horizontal] using hg.horizontal (x - radius k - 1) y
  · unfold Vertical
    rw [← ht.2.2.1]
    exact hg.vertical x (y + radius k)
  · unfold Vertical
    rw [← ht.2.2.2]
    simpa [Vertical] using hg.vertical x (y - radius k - 1)

def ringCoord (x : ℤ) (s : ℕ) : Fin 3 → ℤ := ![x - s, x, x + s]

def ringSamples (g : ℤ → ℤ → Tile) (k : ℕ) (x y : ℤ) (i j : Fin 3) : Tile :=
  g (ringCoord x (radius k + 1) i) (ringCoord y (radius k + 1) j)

def markCorners (f : Fin 3 → Fin 3 → Tile) (i j : Fin 3) : Tile :=
  if i = 1 ∨ j = 1 then f i j else rebump (f i j)

theorem markCorners_arrows (f : Fin 3 → Fin 3 → Tile) (i j : Fin 3) :
    (data (markCorners f i j)).arrows = (data (f i j)).arrows := by
  unfold markCorners
  split <;> simp only [rebump_arrows]

theorem markCorners_interior {f : Fin 3 → Fin 3 → Tile} (hi : ∀ i j, (f i j).val < 40) :
    ∀ i j, (markCorners f i j).val < 40 := by
  intro i j
  unfold markCorners
  split
  · exact hi _ _
  · exact rebump_interior _ (hi _ _)

/-- Local restoration of coverage from four actual corner crosses and a
clipped center. All four midpoints are proved unbumped using the coarse edges. -/
theorem markCorners_geometric {f : Fin 3 → Fin 3 → Tile}
    (hh : ∀ i : Fin 2, ∀ j : Fin 3, Horizontal (f i.castSucc j) (f i.succ j))
    (hv : ∀ i : Fin 3, ∀ j : Fin 2, Vertical (f i j.castSucc) (f i j.succ))
    (h00 : IsCross (f 0 0)) (h20 : IsCross (f 2 0))
    (h02 : IsCross (f 0 2)) (h22 : IsCross (f 2 2))
    (hcenter : (data (f 1 1)).bump = false) : GeometricPatch3 (markCorners f) := by
  have hn := cross_neighbor_bump _ h00 _ (Or.inl (hh 0 0))
  have hw := cross_neighbor_bump _ h00 _ (Or.inr (Or.inr (Or.inl (hv 0 0))))
  have he := cross_neighbor_bump _ h20 _ (Or.inr (Or.inr (Or.inl (hv 2 0))))
  have hs := cross_neighbor_bump _ h02 _ (Or.inl (hh 0 2))
  have hbits : ∀ i j : Fin 3, (data (markCorners f i j)).bump =
      if i = 1 ∨ j = 1 then false else true := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact rebump_cross _ h00
    · exact hw
    · exact rebump_cross _ h02
    · exact hn
    · exact hcenter
    · exact hs
    · exact rebump_cross _ h20
    · exact he
    · exact rebump_cross _ h22
  have hH : ∀ i : Fin 2, ∀ j : Fin 3,
      Horizontal (markCorners f i.castSucc j) (markCorners f i.succ j) := by
    intro i j
    unfold Horizontal
    simp only [markCorners_arrows]
    exact hh i j
  have hV : ∀ i : Fin 3, ∀ j : Fin 2,
      Vertical (markCorners f i j.castSucc) (markCorners f i j.succ) := by
    intro i j
    unfold Vertical
    simp only [markCorners_arrows]
    exact hv i j
  intro i j
  refine ⟨hH i j.castSucc, hV i.castSucc j, hH i j.succ, hV i.succ j, ?_⟩
  simp only [hbits]
  fin_cases i <;> fin_cases j <;> decide

/-- The full coarse edge ring is derived from four skeletons of arbitrary
root orientation. A globally aligned cross lattice is not required. -/
theorem ring_edges {g : ℤ → ℤ → Tile} (hg : CardinalPlane g)
    (k : ℕ) (x y : ℤ) {r0 r1 r2 r3 : Fin 4}
    (hnw : Skeleton g k r0 (x - (radius k + 1 : ℕ)) (y - (radius k + 1 : ℕ)))
    (hne : Skeleton g k r1 (x + (radius k + 1 : ℕ)) (y - (radius k + 1 : ℕ)))
    (hse : Skeleton g k r2 (x + (radius k + 1 : ℕ)) (y + (radius k + 1 : ℕ)))
    (hsw : Skeleton g k r3 (x - (radius k + 1 : ℕ)) (y + (radius k + 1 : ℕ))) :
    (∀ i : Fin 2, ∀ j : Fin 3,
      Horizontal (ringSamples g k x y i.castSucc j) (ringSamples g k x y i.succ j)) ∧
    (∀ i : Fin 3, ∀ j : Fin 2,
      Vertical (ringSamples g k x y i j.castSucc) (ringSamples g k x y i j.succ)) := by
  have qnw := hnw.exit_edges hg
  have qne := hne.exit_edges hg
  have qse := hse.exit_edges hg
  have qsw := hsw.exit_edges hg
  have hs := child_heads_support hg (radius k) x y
    (hnw.boundary_heads hg) (hne.boundary_heads hg) (hse.boundary_heads hg) (hsw.boundary_heads hg)
  have hp := hs (radius k + 1) (by omega) (by omega)
  have ht := axis_edges hg (2 * radius k + 1) x y hs (radius k + 1) (by omega)
  have hE : Horizontal (g x y) (g (x + (radius k + 1 : ℕ)) y) := by
    change (data (g (x + (radius k + 1 : ℕ)) y)).arrows.w = dual (data (g x y)).arrows.e
    rw [← ht.1, hp.1, dual_dual]
  have hW : Horizontal (g (x - (radius k + 1 : ℕ)) y) (g x y) := by
    change (data (g x y)).arrows.w = dual (data (g (x - (radius k + 1 : ℕ)) y)).arrows.e
    rw [hp.2.1, dual_dual, ht.2.1]
  have hS : Vertical (g x y) (g x (y + (radius k + 1 : ℕ))) := by
    change (data (g x (y + (radius k + 1 : ℕ)))).arrows.n = dual (data (g x y)).arrows.s
    rw [← ht.2.2.1, hp.2.2.1, dual_dual]
  have hN : Vertical (g x (y - (radius k + 1 : ℕ))) (g x y) := by
    change (data (g x y)).arrows.n = dual (data (g x (y - (radius k + 1 : ℕ)))).arrows.s
    rw [hp.2.2.2, dual_dual, ht.2.2.2]
  have hs1 (z : ℤ) : z - ((radius k : ℤ) + 1) + radius k + 1 = z := by omega
  have hs2 (z : ℤ) : z + ((radius k : ℤ) + 1) - radius k - 1 = z := by omega
  constructor
  · intro i j
    fin_cases i <;> fin_cases j
    · simpa [ringSamples, ringCoord, hs1, hs2] using qnw.1
    · exact hW
    · simpa [ringSamples, ringCoord, hs1, hs2] using qsw.1
    · simpa [ringSamples, ringCoord, hs1, hs2] using qne.2.1
    · exact hE
    · simpa [ringSamples, ringCoord, hs1, hs2] using qse.2.1
  · intro i j
    fin_cases i <;> fin_cases j
    · simpa [ringSamples, ringCoord, hs1, hs2] using qnw.2.2.1
    · simpa [ringSamples, ringCoord, hs1, hs2] using qsw.2.2.2
    · exact hN
    · exact hS
    · simpa [ringSamples, ringCoord, hs1, hs2] using qne.2.2.1
    · simpa [ringSamples, ringCoord, hs1, hs2] using qse.2.2.2

theorem ring_geometric {g : ℤ → ℤ → Tile} (hg : CardinalPlane g)
    (k : ℕ) (x y : ℤ) {r0 r1 r2 r3 : Fin 4}
    (hnw : Skeleton g k r0 (x - (radius k + 1 : ℕ)) (y - (radius k + 1 : ℕ)))
    (hne : Skeleton g k r1 (x + (radius k + 1 : ℕ)) (y - (radius k + 1 : ℕ)))
    (hse : Skeleton g k r2 (x + (radius k + 1 : ℕ)) (y + (radius k + 1 : ℕ)))
    (hsw : Skeleton g k r3 (x - (radius k + 1 : ℕ)) (y + (radius k + 1 : ℕ)))
    (hc : (data (g x y)).bump = false) :
    GeometricPatch3 (markCorners (ringSamples g k x y)) := by
  obtain ⟨hh, hv⟩ := ring_edges hg k x y hnw hne hse hsw
  exact markCorners_geometric hh hv hnw.root hne.root hsw.root hse.root hc

private theorem rebump_nw : ∀ t : Tile, IsCross t → crossRotation t = 0 →
    rebump t = 2 ∨ rebump t = 3 := by decide

private theorem rebump_se : ∀ t : Tile, IsCross t → crossRotation t = 2 →
    rebump t = 10 ∨ rebump t = 11 := by decide

private theorem unrebump_kind : ∀ (r : Fin 4) (t : Tile),
    BumpedAt r (rebump t) → crossRotation t = r := by decide

/-- An outward NW corner forces outward orientations at the other three roots
at ANY scale. This supplies the intermediate stages of sibling bootstrapping. -/
theorem ring_outward {g : ℤ → ℤ → Tile} (hg : CardinalPlane g)
    (hi : ∀ u v, (g u v).val < 40) (k : ℕ) (x y : ℤ) {r1 r2 r3 : Fin 4}
    (hnw : Skeleton g k 2 (x - (radius k + 1 : ℕ)) (y - (radius k + 1 : ℕ)))
    (hne : Skeleton g k r1 (x + (radius k + 1 : ℕ)) (y - (radius k + 1 : ℕ)))
    (hse : Skeleton g k r2 (x + (radius k + 1 : ℕ)) (y + (radius k + 1 : ℕ)))
    (hsw : Skeleton g k r3 (x - (radius k + 1 : ℕ)) (y + (radius k + 1 : ℕ)))
    (hc : ∃ (r : Fin 4) (axis : Fin 2), g x y = clippedCross r axis) :
    r1 = 3 ∧ r2 = 0 ∧ r3 = 1 := by
  have hcb : (data (g x y)).bump = false := by
    obtain ⟨r, axis, he⟩ := hc
    rw [he]
    exact (clippedCross_properties r axis).2
  have hgeom := ring_geometric hg k x y hnw hne hse hsw hcb
  have hseed : markCorners (ringSamples g k x y) 0 0 = 10 ∨
      markCorners (ringSamples g k x y) 0 0 = 11 :=
    rebump_se _ hnw.root hnw.rotation
  have hout := outward_crosses (markCorners_interior (fun _ _ => hi _ _)) hgeom hseed hc
  have hNE := unrebump_kind 3 _ (show BumpedAt 3 (markCorners (ringSamples g k x y) 2 0) from
    hout.1.imp (fun he => congrArg Fin.val he) (fun he => congrArg Fin.val he))
  have hSE := unrebump_kind 0 _ (show BumpedAt 0 (markCorners (ringSamples g k x y) 2 2) from
    hout.2.2.imp (fun he => congrArg Fin.val he) (fun he => congrArg Fin.val he))
  have hSW := unrebump_kind 1 _ (show BumpedAt 1 (markCorners (ringSamples g k x y) 0 2) from
    hout.2.1.imp (fun he => congrArg Fin.val he) (fun he => congrArg Fin.val he))
  exact ⟨hne.rotation.symm.trans hNE, hse.rotation.symm.trans hSE, hsw.rotation.symm.trans hSW⟩

/-- The final inward NW corner instead forces the three siblings' inward
orientations. The same derived ring works at rank zero and every higher rank. -/
theorem ring_inward {g : ℤ → ℤ → Tile} (hg : CardinalPlane g)
    (hi : ∀ u v, (g u v).val < 40) (k : ℕ) (x y : ℤ) {r1 r2 r3 : Fin 4}
    (hnw : Skeleton g k 0 (x - (radius k + 1 : ℕ)) (y - (radius k + 1 : ℕ)))
    (hne : Skeleton g k r1 (x + (radius k + 1 : ℕ)) (y - (radius k + 1 : ℕ)))
    (hse : Skeleton g k r2 (x + (radius k + 1 : ℕ)) (y + (radius k + 1 : ℕ)))
    (hsw : Skeleton g k r3 (x - (radius k + 1 : ℕ)) (y + (radius k + 1 : ℕ)))
    (hc : (data (g x y)).bump = false) : r1 = 1 ∧ r2 = 2 ∧ r3 = 3 := by
  have hgeom := ring_geometric hg k x y hnw hne hse hsw hc
  have hseed : markCorners (ringSamples g k x y) 0 0 = 2 ∨
      markCorners (ringSamples g k x y) 0 0 = 3 :=
    rebump_nw _ hnw.root hnw.rotation
  have hm := macro_cross3_nw (markCorners_interior (fun _ _ => hi _ _)) hgeom hseed
  exact ⟨hne.rotation.symm.trans (unrebump_kind 1 _ (hm.corner 1)),
    hse.rotation.symm.trans (unrebump_kind 2 _ (hm.corner 2)),
    hsw.rotation.symm.trans (unrebump_kind 3 _ (hm.corner 3))⟩

end PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles.CrossSkeleton
