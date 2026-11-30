module

/-
Finite-window arrow contraction and explicit coarse bump restoration. The four
fine macro groups are premises here; RobinsonSecondRank derives them from the
actual seed and local matching. No global parity or iterable hierarchy is asserted.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonCorridors

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles

def even7 (i : Fin 4) : Fin 7 := ⟨2 * i.val, by omega⟩
def odd7 (i : Fin 3) : Fin 7 := ⟨2 * i.val + 1, by omega⟩

/-- Set a cross's existing bump bit; do not invent a new tile or change arrows.
Noncross tiles are unchanged. -/
def rebump (t : Tile) : Tile :=
  if h : t.val < 16 then ⟨4 * (t.val / 4) + 2 + t.val % 2, by omega⟩ else t

theorem rebump_arrows : ∀ t : Tile, (data (rebump t)).arrows = (data t).arrows := by decide

theorem rebump_cross : ∀ t : Tile, IsCross t → (data (rebump t)).bump = true := by decide

theorem rebump_interior : ∀ t : Tile, t.val < 40 → (rebump t).val < 40 := by decide

/-- Only the four coarse corners are rebumped. The center and edges are raw samples. -/
def coarse7 (g : Fin 7 → Fin 7 → Tile) (x y : Fin 3) : Tile :=
  if x = 1 ∨ y = 1 then g (odd7 x) (odd7 y) else rebump (g (odd7 x) (odd7 y))

theorem coarse7_arrows (g : Fin 7 → Fin 7 → Tile) (x y : Fin 3) :
    (data (coarse7 g x y)).arrows = (data (g (odd7 x) (odd7 y))).arrows := by
  unfold coarse7
  split <;> simp only [rebump_arrows]

theorem coarse7_interior {g : Fin 7 → Fin 7 → Tile} (hi : ∀ x y, (g x y).val < 40) :
    ∀ x y, (coarse7 g x y).val < 40 := by
  intro x y
  unfold coarse7
  split
  · exact hi _ _
  · exact rebump_interior _ (hi _ _)

theorem MacroCross3.corner_crosses {g : Fin 3 → Fin 3 → Tile} (h : MacroCross3 g) :
    IsCross (g 0 0) ∧ IsCross (g 2 0) ∧ IsCross (g 0 2) ∧ IsCross (g 2 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases h.1 with h | h <;> rw [h] <;> decide
  · rcases h.2.1 with h | h <;> rw [h] <;> decide
  · rcases h.2.2.1 with h | h <;> rw [h] <;> decide
  · rcases h.2.2.2.1 with h | h <;> rw [h] <;> decide

theorem MacroCross3.center_clipped {g : Fin 3 → Fin 3 → Tile} (h : MacroCross3 g) :
    IsCross (g 1 1) ∧ (data (g 1 1)).bump = false := by
  obtain ⟨r, axis, he, _⟩ := h.2.2.2.2
  rw [he]
  exact clippedCross_properties r axis

/-- Cardinal matching contracts over the sixteen derived fine crosses. -/
theorem sampled_edges {g : Fin 7 → Fin 7 → Tile} (hg : GeometricPatch g)
    (hc : ∀ x y : Fin 4, IsCross (g (even7 x) (even7 y))) :
    (∀ x : Fin 2, ∀ y : Fin 3,
      Horizontal (g (odd7 x.castSucc) (odd7 y)) (g (odd7 x.succ) (odd7 y))) ∧
    (∀ x : Fin 3, ∀ y : Fin 2,
      Vertical (g (odd7 x) (odd7 y.castSucc)) (g (odd7 x) (odd7 y.succ))) := by
  constructor
  · intro x y
    fin_cases x <;> fin_cases y
    · exact horizontal_contract (hc 1 0) (hc 1 1) (hg.vertical 2 0) (hg.vertical 2 1) (hg.horizontal 1 1) (hg.horizontal 2 1)
    · exact horizontal_contract (hc 1 1) (hc 1 2) (hg.vertical 2 2) (hg.vertical 2 3) (hg.horizontal 1 3) (hg.horizontal 2 3)
    · exact horizontal_contract (hc 1 2) (hc 1 3) (hg.vertical 2 4) (hg.vertical 2 5) (hg.horizontal 1 5) (hg.horizontal 2 5)
    · exact horizontal_contract (hc 2 0) (hc 2 1) (hg.vertical 4 0) (hg.vertical 4 1) (hg.horizontal 3 1) (hg.horizontal 4 1)
    · exact horizontal_contract (hc 2 1) (hc 2 2) (hg.vertical 4 2) (hg.vertical 4 3) (hg.horizontal 3 3) (hg.horizontal 4 3)
    · exact horizontal_contract (hc 2 2) (hc 2 3) (hg.vertical 4 4) (hg.vertical 4 5) (hg.horizontal 3 5) (hg.horizontal 4 5)
  · intro x y
    fin_cases x <;> fin_cases y
    · exact vertical_contract (hc 0 1) (hc 1 1) (hg.horizontal 0 2) (hg.horizontal 1 2) (hg.vertical 1 1) (hg.vertical 1 2)
    · exact vertical_contract (hc 0 2) (hc 1 2) (hg.horizontal 0 4) (hg.horizontal 1 4) (hg.vertical 1 3) (hg.vertical 1 4)
    · exact vertical_contract (hc 1 1) (hc 2 1) (hg.horizontal 2 2) (hg.horizontal 3 2) (hg.vertical 3 1) (hg.vertical 3 2)
    · exact vertical_contract (hc 1 2) (hc 2 2) (hg.horizontal 2 4) (hg.horizontal 3 4) (hg.vertical 3 3) (hg.vertical 3 4)
    · exact vertical_contract (hc 2 1) (hc 3 1) (hg.horizontal 4 2) (hg.horizontal 5 2) (hg.vertical 5 1) (hg.vertical 5 2)
    · exact vertical_contract (hc 2 2) (hc 3 2) (hg.horizontal 4 4) (hg.horizontal 5 4) (hg.vertical 5 3) (hg.vertical 5 4)

/-- Explicit local restoration of the coarse bump constraint. The fine samples
alone do not satisfy it. -/
theorem coarse7_geometric {g : Fin 7 → Fin 7 → Tile} (hg : GeometricPatch g)
    (hc : ∀ x y : Fin 4, IsCross (g (even7 x) (even7 y)))
    (h00 : IsCross (g 1 1)) (h20 : IsCross (g 5 1))
    (h02 : IsCross (g 1 5)) (h22 : IsCross (g 5 5))
    (hcenter : (data (g 3 3)).bump = false) : GeometricPatch3 (coarse7 g) := by
  obtain ⟨hh, hv⟩ := sampled_edges hg hc
  have hn : (data (g 3 1)).bump = false :=
    cross_neighbor_bump _ h00 _ (Or.inl (hh 0 0))
  have hw : (data (g 1 3)).bump = false :=
    cross_neighbor_bump _ h00 _ (Or.inr (Or.inr (Or.inl (hv 0 0))))
  have he : (data (g 5 3)).bump = false :=
    cross_neighbor_bump _ h20 _ (Or.inr (Or.inr (Or.inl (hv 2 0))))
  have hs : (data (g 3 5)).bump = false :=
    cross_neighbor_bump _ h02 _ (Or.inl (hh 0 2))
  have hbits : ∀ x y : Fin 3, (data (coarse7 g x y)).bump =
      if x = 1 ∨ y = 1 then false else true := by
    intro x y
    fin_cases x <;> fin_cases y
    · exact rebump_cross _ h00
    · exact hw
    · exact rebump_cross _ h02
    · exact hn
    · exact hcenter
    · exact hs
    · exact rebump_cross _ h20
    · exact he
    · exact rebump_cross _ h22
  have hH : ∀ x : Fin 2, ∀ y : Fin 3,
      Horizontal (coarse7 g x.castSucc y) (coarse7 g x.succ y) := by
    intro x y
    unfold Horizontal
    simp only [coarse7_arrows]
    exact hh x y
  have hV : ∀ x : Fin 3, ∀ y : Fin 2,
      Vertical (coarse7 g x y.castSucc) (coarse7 g x y.succ) := by
    intro x y
    unfold Vertical
    simp only [coarse7_arrows]
    exact hv x y
  intro x y
  refine ⟨hH x y.castSucc, hV x.castSucc y, hH x y.succ, hV x.succ y, ?_⟩
  simp only [hbits]
  fin_cases x <;> fin_cases y <;> decide

end PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles
