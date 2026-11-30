module

/-
The explicit B pattern tiles a torus at every side length at least two.
This is only the B layer. BoardScaffoldBoards pairs it with the actual
power-of-two Robinson/Kari boards constructed in RobinsonBoards.
-/
public import PeriodicDomino.Internal.HaltingToTiling.BoardRectangle

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.BoardBorderTiles

private theorem next_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x : Fin n) :
    (x+1).val = if x.val+1 = n then 0 else x.val+1 := by
  have hone : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  simp only [Fin.val_add, hone]
  split_ifs with he
  · rw [he, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

set_option maxHeartbeats 4000000 in
theorem board_toroidal {n : ℕ} [NeZero n] (hn : 2 ≤ n) : Toroidal (board (n := n)) := by
  intro x y
  have hx := next_val hn x
  have hy := next_val hn y
  constructor
  · unfold Horizontal board
    rw [hx]
    split_ifs <;> simp_all [data, dual]
    all_goals omega
  constructor
  · unfold Vertical board
    rw [hy]
    split_ifs <;> simp_all [data, dual]
    all_goals omega
  · unfold Diagonal board
    rw [hx, hy]
    split_ifs <;> simp_all [data, RobinsonTiles.reversePort]
    all_goals
      have hz : (0 : Fin n).val = 0 := by
        change 0 % n = 0
        exact Nat.zero_mod n
      omega

end PeriodicDomino.Internal.HaltingToTiling.BoardBorderTiles
