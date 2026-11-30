module

/-
Pair the actual all-power-of-two A boards with the already proved B-board
family. These are genuine same-size scaffold witnesses for machine overlay.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonBoards
public import PeriodicDomino.Internal.HaltingToTiling.BoardScaffold
public import PeriodicDomino.Internal.HaltingToTiling.BoardBorderBoards

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.BoardScaffold

private theorem b_border {n : ℕ} (hn : 2 ≤ n) (x y : Fin n) :
    BoardBorderTiles.SEBorder (BoardBorderTiles.board x y) ↔ x.val+1 = n ∨ y.val+1 = n := by
  unfold BoardBorderTiles.board
  split_ifs <;> simp_all [BoardBorderTiles.SEBorder] <;> omega

def powerBoard (r : ℕ) (x y : Fin (2^(r+1))) : Tile :=
  (RobinsonTiles.powerBoard r x y, BoardBorderTiles.board x y)

theorem powerBoard_shape (r : ℕ) (x y : Fin (2^(r+1))) :
    (powerBoard r x y).2 = BoardBorderTiles.board x y := rfl

theorem powerBoard_toroidal (r : ℕ) : Toroidal (powerBoard r) := by
  have hn : 2 ≤ 2^(r+1) := by
    have h := Nat.one_le_pow r 2 (by decide)
    rw [Nat.pow_succ]
    omega
  refine ⟨?_, RobinsonTiles.powerBoard_toroidal r, BoardBorderTiles.board_toroidal hn⟩
  intro x y
  change RobinsonTiles.IsBoundary (RobinsonTiles.powerBoard r x y) ↔
    BoardBorderTiles.SEBorder (BoardBorderTiles.board x y)
  rw [RobinsonTiles.Refinement.frame_boundary (RobinsonTiles.powerBoard_frame r), b_border hn]

/-- Every positive power of two has an actual scaffold, with the exact B shape
required by the forward machine overlay. No certificate is assumed as input. -/
theorem power_board_exists {r : ℕ} (hr : 0 < r) :
    ∃ a : Fin (2^r) → Fin (2^r) → Tile, Toroidal a ∧
      ∀ x y, (a x y).2 = BoardBorderTiles.board x y := by
  cases r with
  | zero => omega
  | succ r => exact ⟨powerBoard r, powerBoard_toroidal r, powerBoard_shape r⟩

end PeriodicDomino.Internal.HaltingToTiling.BoardScaffold
