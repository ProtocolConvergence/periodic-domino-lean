module

/-
Actual boundary-controlled Robinson/Kari A boards at every positive power of
two. Iterate the proved local doubling construction, not a hierarchy assumed
from a plane and not a search certificate at finitely many sizes.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonBoardDoubling

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles

open Refinement

theorem power_step (r : ℕ) : 2 ^ (r+1+1) = 2 * 2 ^ (r+1) := by
  rw [Nat.pow_succ, Nat.mul_comm]

/-- Index r has side 2^(r+1), starting with the genuine side-two board. -/
def powerBoard : (r : ℕ) → Fin (2^(r+1)) → Fin (2^(r+1)) → Tile
  | 0 => board2
  | r+1 => fun x y => double (powerBoard r) (Fin.cast (power_step r) x) (Fin.cast (power_step r) y)

theorem toroidal_cast {m n : ℕ} [NeZero m] [NeZero n] (h : m = n)
    {g : Fin n → Fin n → Tile} (hg : Toroidal g) :
    Toroidal (fun x y : Fin m => g (Fin.cast h x) (Fin.cast h y)) := by
  subst n; exact hg

theorem frame_cast {m n : ℕ} (h : m = n) {g : Fin n → Fin n → Tile} (hf : Frame g) :
    Frame (fun x y : Fin m => g (Fin.cast h x) (Fin.cast h y)) := by
  subst n; exact hf

theorem powerBoard_toroidal (r : ℕ) : Toroidal (powerBoard r) := by
  induction r with
  | zero => exact board2_toroidal
  | succ r ih => exact toroidal_cast (power_step r) (double_toroidal ih)

theorem powerBoard_frame (r : ℕ) : Frame (powerBoard r) := by
  induction r with
  | zero => unfold Frame powerBoard East South; decide
  | succ r ih => exact frame_cast (power_step r) (double_frame ih)

theorem powerBoard_boundary (r : ℕ) (x y : Fin (2^(r+1))) :
    IsBoundary (powerBoard r x y) ↔ x.val = 2^(r+1)-1 ∨ y.val = 2^(r+1)-1 := by
  rw [frame_boundary (powerBoard_frame r)]
  have := x.isLt
  omega

/-- Unbounded genuine boards: all arrows, Kari labels, bump coverage, and
both seams match; A₂ occurs exactly on the east/south boundary. -/
theorem power_board_exists {r : ℕ} (hr : 0 < r) :
    ∃ g : Fin (2^r) → Fin (2^r) → Tile, Toroidal g ∧
      ∀ x y, IsBoundary (g x y) ↔ x.val = 2^r-1 ∨ y.val = 2^r-1 := by
  cases r with
  | zero => omega
  | succ r => exact ⟨powerBoard r, powerBoard_toroidal r, powerBoard_boundary r⟩

end PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles
