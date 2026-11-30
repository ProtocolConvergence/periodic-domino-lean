module

/-
Select a positive square torus from a finite commuting constraint graph.
Multiplying the two orbit periods closes both directions at the same size.
The selected torus need not retain any particular occurrence in the input.
-/
public import PeriodicDomino.Internal.PeriodicGrid
public import Mathlib.Algebra.Ring.Fin

@[expose] public section

set_option autoImplicit false
open scoped Fin.CommRing

namespace PeriodicDomino.Internal

theorem torusPred_eq_sub_one {n : ℕ} (i : Fin (n+1)) : torusPred i = i-1 := by
  apply Fin.ext
  rw [torusPred_val, Fin.coe_sub_one]
  by_cases h : i = 0
  · subst i
    simp only [Fin.val_zero, ite_true, Nat.add_sub_cancel]
  · have hv : i.val ≠ 0 := by intro hv; exact h (Fin.ext hv)
    rw [if_neg hv, if_neg h]

private theorem iterate_period_mul {A : Type} (f : A → A) (z : A) {p : ℕ}
    (hp : f^[p] z = z) (k : ℕ) : f^[p*k] z = z := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, hp, ih]

/-- A square size k+1 makes positivity explicit, including the side-one case.
No injectivity of the original commuting parent maps is required. -/
theorem FiniteGrid.square_torus {A : Type} {H V : A → A → Prop} (g : FiniteGrid A H V) :
    ∃ k, ∃ f : Fin (k+1) → Fin (k+1) → A,
      (∀ x y, H (f x y) (f (x+1) y)) ∧ (∀ x y, V (f x y) (f x (y+1))) := by
  obtain ⟨z, w, h, hw, hh, hl, hr⟩ :=
    finite_commuting_maps_common_periodic_point g.west g.north g.commute
  have hl' := iterate_period_mul g.west z hl h
  have hr' : g.north^[w*h] z = z := by
    simpa only [Nat.mul_comm] using iterate_period_mul g.north z hr w
  have hp : 0 < w*h := Nat.mul_pos hw hh
  obtain ⟨k, hk⟩ : ∃ k, w*h = k+1 := ⟨w*h-1, by omega⟩
  rw [hk] at hl' hr'
  let node (x y : Fin (k+1)) := reverseOrbit g.west (reverseOrbit g.north z y) x
  have hwest (x y : Fin (k+1)) : node (x-1) y = g.west (node x y) := by
    have hl'' : g.west^[k+1] (reverseOrbit g.north z y) = reverseOrbit g.north z y := by
      unfold reverseOrbit
      rw [(g.commute.iterate_iterate _ _).eq, hl']
    dsimp only [node]
    rw [← torusPred_eq_sub_one, reverseOrbit_pred g.west _ hl'']
  have hnorth (x y : Fin (k+1)) : node x (y-1) = g.north (node x y) := by
    dsimp only [node]
    rw [← torusPred_eq_sub_one, reverseOrbit_pred g.north z hr']
    exact (g.commute.iterate_left _).eq _
  refine ⟨k, fun x y => g.label (node x y), ?_, ?_⟩
  · intro x y
    have he := g.horizontal (node (x+1) y)
    rw [← hwest] at he
    have hcancel : (x+1 : Fin (k+1))-1 = x := add_sub_cancel_right x 1
    rw [hcancel] at he
    exact he
  · intro x y
    have he := g.vertical (node x (y+1))
    rw [← hnorth] at he
    simpa only [add_sub_cancel_right] using he

end PeriodicDomino.Internal
