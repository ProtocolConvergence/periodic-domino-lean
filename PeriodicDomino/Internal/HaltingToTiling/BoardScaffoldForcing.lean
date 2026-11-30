module

/-
A₁ aperiodicity supplies the previously missing first boundary occurrence.
The existing square-extraction theorem then applies to every actual scaffold
torus. This does not construct all-size boards or add the machine overlay.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonAperiodicity
public import PeriodicDomino.Internal.HaltingToTiling.BoardScaffoldSquares

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.BoardScaffold

variable {n : ℕ} [NeZero n]

theorem Toroidal.boundary_exists {g : Fin n → Fin n → Tile} (hg : Toroidal g) :
    ∃ x y, RobinsonTiles.IsBoundary (g x y).1 := hg.2.1.boundary_exists

theorem Toroidal.nw_exists {g : Fin n → Fin n → Tile} (hg : Toroidal g) :
    ∃ x y, (g x y).2 = .nw := boundary_forces_nw hg hg.boundary_exists

/-- Actual retained tiles and the exact boundary/interior characterization,
now without an assumed A₂ occurrence or square certificate. -/
theorem Toroidal.square_exists {g : Fin n → Fin n → Tile} (hg : Toroidal g) :
    ∃ x y k, 0 < k ∧ k < n ∧
      (∀ u v : Fin (k + 1), (patch g x y u v).2 = BoardBorderTiles.board u v) ∧
      (∀ u v : Fin (k + 1), RobinsonTiles.IsBoundary (patch g x y u v).1 ↔
        u.val = k ∨ v.val = k) := boundary_forces_square hg hg.boundary_exists

end PeriodicDomino.Internal.HaltingToTiling.BoardScaffold
