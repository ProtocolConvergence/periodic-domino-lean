module

/-
Transport of the full B square-forcing theorem to the actual A/B scaffold.
A₂ occurs exactly on the eastern/southern boundary of the extracted patch.
BoardScaffoldForcing supplies A₂ occurrence using the A₁ no-period theorem.
-/
public import PeriodicDomino.Internal.HaltingToTiling.BoardScaffold
public import PeriodicDomino.Internal.HaltingToTiling.BoardSquareForcing

@[expose] public section

set_option autoImplicit false
open scoped Fin.CommRing

namespace PeriodicDomino.Internal.HaltingToTiling.BoardScaffold

variable {n : ℕ} [NeZero n]

def patch (g : Fin n → Fin n → Tile) (x y : Fin n) {k : ℕ}
    (u v : Fin (k+1)) : Tile :=
  g (x + (Nat.cast u.val : Fin n)) (y + (Nat.cast v.val : Fin n))

/-- The extracted square retains actual tiles from the original torus.
The A layer is A₁ everywhere except exactly the east/south boundary. -/
theorem nw_forces_square {g : Fin n → Fin n → Tile} (hg : Toroidal g)
    {x y : Fin n} (ho : (g x y).2 = .nw) :
    ∃ k, 0 < k ∧ k < n ∧
      (∀ u v : Fin (k+1), (patch g x y u v).2 = BoardBorderTiles.board u v) ∧
      (∀ u v : Fin (k+1), RobinsonTiles.IsBoundary (patch g x y u v).1 ↔
        u.val = k ∨ v.val = k) := by
  obtain ⟨k, hk, hkn, _, hb⟩ := BoardBorderTiles.nw_forces_square hg.2.2 ho
  refine ⟨k, hk, hkn, hb, ?_⟩
  intro u v
  have ht : (patch g x y u v).2 = BoardBorderTiles.board u v := hb u v
  calc
    RobinsonTiles.IsBoundary (patch g x y u v).1 ↔ BoardBorderTiles.SEBorder (patch g x y u v).2 := hg.1 _ _
    _ ↔ BoardBorderTiles.SEBorder (BoardBorderTiles.board u v) := by rw [ht]
    _ ↔ u.val = k ∨ v.val = k := BoardBorderTiles.board_seBorder hk u v

/-- Conditional only on a boundary tile actually occurring, not on an
assumed square/board certificate. BoardScaffoldForcing supplies this premise. -/
theorem boundary_forces_square {g : Fin n → Fin n → Tile} (hg : Toroidal g)
    (hb : ∃ x y, RobinsonTiles.IsBoundary (g x y).1) :
    ∃ x y k, 0 < k ∧ k < n ∧
      (∀ u v : Fin (k+1), (patch g x y u v).2 = BoardBorderTiles.board u v) ∧
      (∀ u v : Fin (k+1), RobinsonTiles.IsBoundary (patch g x y u v).1 ↔
        u.val = k ∨ v.val = k) := by
  obtain ⟨x, y, ho⟩ := boundary_forces_nw hg hb
  exact ⟨x, y, nw_forces_square hg ho⟩

end PeriodicDomino.Internal.HaltingToTiling.BoardScaffold
