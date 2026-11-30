module

/-
Lift the finite context-sensitive refinement certificate to arbitrary torus
sizes. Modular predecessor identities include both repeating border seams.
The two independent boundary flags preserve the exact east/south frame.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonBoardRefinement
public import Mathlib.Algebra.Ring.Fin

@[expose] public section

set_option autoImplicit false
open scoped Fin.CommRing

namespace PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles.Refinement

variable {n : ℕ}

def even (i : Fin n) : Fin (2*n) := ⟨2*i.val, by omega⟩
def odd (i : Fin n) : Fin (2*n) := ⟨2*i.val+1, by omega⟩
def half (i : Fin (2*n)) : Fin n := ⟨i.val/2, by omega⟩

@[simp] theorem half_even (i : Fin n) : half (even i) = i := by apply Fin.ext; dsimp [half, even]; omega
@[simp] theorem half_odd (i : Fin n) : half (odd i) = i := by apply Fin.ext; dsimp [half, odd]; omega

/-- Every fine coordinate is exactly one of the two positions over a coarse one. -/
theorem double_induction {P : Fin (2*n) → Prop}
    (he : ∀ i : Fin n, P (even i)) (ho : ∀ i : Fin n, P (odd i)) (x : Fin (2*n)) : P x := by
  have hx : x = even (half x) ∨ x = odd (half x) := by
    have hm := Nat.mod_lt x.val (by decide : 0 < 2)
    have hd := Nat.mod_add_div x.val 2
    by_cases h : x.val % 2 = 0
    · left; apply Fin.ext; dsimp [half, even]; omega
    · right; apply Fin.ext; dsimp [half, odd]; omega
  rcases hx with hx | hx
  · rw [hx]; exact he _
  · rw [hx]; exact ho _

variable [NeZero n]

theorem val_prev (i : Fin n) : (i-1).val = if i.val = 0 then n-1 else i.val-1 := by
  by_cases h : i.val = 0
  · have hi : i = 0 := Fin.ext h
    subst i
    simp only [Fin.val_zero, ite_true, zero_sub]
    cases n with
    | zero => exact False.elim (NeZero.ne 0 rfl)
    | succ m => exact Fin.coe_neg_one
  · rw [if_neg h, Fin.val_sub_one_of_ne_zero (by intro hi; exact h (congrArg Fin.val hi))]

theorem prev_odd (i : Fin n) : odd i - 1 = even i := by
  apply Fin.ext
  rw [val_prev]
  dsimp [odd, even]

theorem prev_even (i : Fin n) : even i - 1 = odd (i-1) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  apply Fin.ext
  rw [val_prev]
  change (if 2*i.val = 0 then 2*n-1 else 2*i.val-1) = 2*(i-1).val+1
  rw [val_prev]
  split_ifs <;> omega

/-- Actual fine tiles, using only the parent and the north/west vertex context. -/
def double (g : Fin n → Fin n → Tile) (x y : Fin (2*n)) : Tile :=
  let i := half x
  let j := half y
  if x.val % 2 = 0 then
    if y.val % 2 = 0 then cornerChild (g (i-1) (j-1)) (g i (j-1)) (g (i-1) j) (g i j)
    else westChild (g (i-1) j) (g i j)
  else if y.val % 2 = 0 then northChild (g i (j-1)) (g i j)
  else clip (g i j)

@[simp] theorem double_even_even (g : Fin n → Fin n → Tile) (i j : Fin n) :
    double g (even i) (even j) =
      cornerChild (g (i-1) (j-1)) (g i (j-1)) (g (i-1) j) (g i j) := by
  simp only [double, half_even]; simp [even]
@[simp] theorem double_odd_even (g : Fin n → Fin n → Tile) (i j : Fin n) :
    double g (odd i) (even j) = northChild (g i (j-1)) (g i j) := by
  simp only [double, half_even, half_odd]; simp [even, odd]
@[simp] theorem double_even_odd (g : Fin n → Fin n → Tile) (i j : Fin n) :
    double g (even i) (odd j) = westChild (g (i-1) j) (g i j) := by
  simp only [double, half_even, half_odd]; simp [even, odd]
@[simp] theorem double_odd_odd (g : Fin n → Fin n → Tile) (i j : Fin n) :
    double g (odd i) (odd j) = clip (g i j) := by
  simp only [double, half_odd]; simp [odd]

/-- Reindex the four coarse edges at their common southeast endpoint. -/
theorem matches_at {g : Fin n → Fin n → Tile} (hg : Toroidal g) (i j : Fin n) :
    Matches (clip (g (i-1) (j-1))) (westChild (g (i-1) (j-1)) (g i (j-1)))
      (northChild (g (i-1) (j-1)) (g (i-1) j))
      (cornerChild (g (i-1) (j-1)) (g i (j-1)) (g (i-1) j) (g i j)) ∧
    Matches (westChild (g (i-1) (j-1)) (g i (j-1))) (clip (g i (j-1)))
      (cornerChild (g (i-1) (j-1)) (g i (j-1)) (g (i-1) j) (g i j))
      (northChild (g i (j-1)) (g i j)) ∧
    Matches (northChild (g (i-1) (j-1)) (g (i-1) j))
      (cornerChild (g (i-1) (j-1)) (g i (j-1)) (g (i-1) j) (g i j))
      (clip (g (i-1) j)) (westChild (g (i-1) j) (g i j)) ∧
    Matches (cornerChild (g (i-1) (j-1)) (g i (j-1)) (g (i-1) j) (g i j))
      (northChild (g i (j-1)) (g i j)) (westChild (g (i-1) j) (g i j)) (clip (g i j)) := by
  have h := hg (i-1) (j-1)
  have ht := (hg (i-1) (j-1-1)).2.1
  have hl := (hg (i-1-1) (j-1)).1
  simp only [sub_add_cancel] at h ht hl
  exact local_matches _ _ ht _ hl _ h.2.1 h.1 h.2.2.1.symm h.2.2.2

theorem double_toroidal {g : Fin n → Fin n → Tile} (hg : Toroidal g) : Toroidal (double g) := by
  have h (x y : Fin (2*n)) :
      Matches (double g (x-1) (y-1)) (double g x (y-1)) (double g (x-1) y) (double g x y) := by
    induction x using double_induction <;> induction y using double_induction <;>
      simp only [prev_even, prev_odd, double_even_even, double_odd_even, double_even_odd, double_odd_odd]
    · exact (matches_at hg _ _).1
    · exact (matches_at hg _ _).2.2.1
    · exact (matches_at hg _ _).2.1
    · exact (matches_at hg _ _).2.2.2
  intro x y
  simpa only [add_sub_cancel_right] using h (x+1) (y+1)

/-- Separate east and south flags also prescribe their unique shared corner. -/
def Frame (g : Fin n → Fin n → Tile) : Prop :=
  (∀ x y, East (g x y) ↔ x.val + 1 = n) ∧ (∀ x y, South (g x y) ↔ y.val + 1 = n)

omit [NeZero n] in
theorem frame_boundary {g : Fin n → Fin n → Tile} (hf : Frame g) (x y : Fin n) :
    IsBoundary (g x y) ↔ x.val + 1 = n ∨ y.val + 1 = n := by
  rw [boundary_iff, hf.1, hf.2]

theorem double_frame {g : Fin n → Fin n → Tile} (hf : Frame g) : Frame (double g) := by
  have hc (a b c d : Tile) : ¬ East (cornerChild a b c d) ∧ ¬ South (cornerChild a b c d) := by
    have hi := cornerChild_interior a b c d
    have hb : ¬ IsBoundary (cornerChild a b c d) := by unfold IsBoundary; omega
    simpa only [boundary_iff, not_or] using hb
  constructor <;> intro x y <;>
    induction x using double_induction <;> induction y using double_induction <;>
    simp only [double_even_even, double_odd_even, double_even_odd, double_odd_odd]
  · simp only [(hc _ _ _ _).1, false_iff, even, Fin.val_mk]; omega
  · simp only [(westChild_boundary _ _).1, false_iff, even, Fin.val_mk]; omega
  · rw [(northChild_boundary _ _).1, hf.1]; simp only [odd, Fin.val_mk]; omega
  · rw [(clip_boundary _).1, hf.1]; simp only [odd, Fin.val_mk]; omega
  · simp only [(hc _ _ _ _).2, false_iff, even, Fin.val_mk]; omega
  · rw [(westChild_boundary _ _).2, hf.2]; simp only [odd, Fin.val_mk]; omega
  · simp only [(northChild_boundary _ _).2, false_iff, even, Fin.val_mk]; omega
  · rw [(clip_boundary _).2, hf.2]; simp only [odd, Fin.val_mk]; omega

end PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles.Refinement
