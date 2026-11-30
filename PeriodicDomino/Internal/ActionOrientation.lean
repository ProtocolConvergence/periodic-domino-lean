module

/- Global orientation and block alignment of the encoded action plane.
These results concern genuine action tilings, not physical normalization. -/
public import PeriodicDomino.Internal.ActionRoles
public import PeriodicDomino.Internal.ActionTorus
public import Mathlib.Data.ZMod.Basic

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Wang
open PeriodicDomino.Internal

/-- The second edge of the action diamond propagates orientation northward. -/
theorem ActionRoles.diamond_orientation_north {a b c d f g : ℕ}
    (h : ActionRoles b d c) (hwest : ActionRoles f a b) (hnorth : ActionRoles a g d) :
    StandardRoles b d c ↔ StandardRoles a g d := by
  simp only [ActionRoles, StandardRoles] at h
  rcases h with h | h
  all_goals rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals simp_all [ActionRoles, StandardRoles]
  all_goals omega

/-- A standard action cannot also have the transposed orientation. -/
theorem StandardRoles.not_transposed {a b c : ℕ} (h : StandardRoles a b c) :
    ¬ StandardRoles b a c := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals simp [StandardRoles]

/-- Genuine encoded actions on the entire plane have one orientation.
No periodicity, payload constraints, or determinism are needed for this fact. -/
theorem actionRoles_plane_orientation (v : ℤ → ℤ → ℕ)
    (ha : ∀ x y, ActionRoles (v (x-1) y) (v x (y-1)) (v x y)) :
    (∀ x y, StandardRoles (v (x-1) y) (v x (y-1)) (v x y)) ∨
    (∀ x y, StandardRoles (v x (y-1)) (v (x-1) y) (v x y)) := by
  let o (x y : ℤ) := StandardRoles (v (x-1) y) (v x (y-1)) (v x y)
  have hw (x y : ℤ) : o (x+1) y = o x y := by
    apply propext
    simpa only [o, add_sub_cancel_right] using
      (ha (x+1) y).diamond_orientation (ha (x+1-1) y) (ha (x+1) (y-1))
  have hn (x y : ℤ) : o x (y+1) = o x y := by
    apply propext
    simpa only [o, add_sub_cancel_right] using
      (ha x (y+1)).diamond_orientation_north (ha (x-1) (y+1)) (ha x (y+1-1))
  have hc (x y : ℤ) : o x y = o 0 0 :=
    (eq_zero_of_unit_period (fun z => o z y) (fun z => hw z y) x).trans
      (eq_zero_of_unit_period (o 0) (hn 0) y)
  by_cases h : o 0 0
  · left
    intro x y
    change o x y
    rwa [hc]
  · right
    intro x y
    rcases ha x y with hs | hs
    · exact False.elim (h ((hc x y).mp hs))
    · exact hs

/-- Coordinate phases in the 3×3 role block. -/
def rowPhase (role : ℕ) : ZMod 3 := roleRow role

def colPhase (role : ℕ) : ZMod 3 := roleCol role

/-- A standard action advances one column from its west input and one row
from its north input, including both macro-block seams. -/
theorem StandardRoles.phases {a b c : ℕ} (h : StandardRoles a b c) :
    rowPhase a = rowPhase c ∧ rowPhase b + 1 = rowPhase c ∧
    colPhase a + 1 = colPhase c ∧ colPhase b = colPhase c := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals decide

/-- Local role phases determine the global block coordinates exactly.
In particular, no independent block offsets can be chosen in different rows. -/
theorem standardRoles_plane_phases (v : ℤ → ℤ → ℕ)
    (ha : ∀ x y, StandardRoles (v (x-1) y) (v x (y-1)) (v x y)) :
    ∀ x y, rowPhase (v x y) = rowPhase (v 0 0) + (y : ZMod 3) ∧
      colPhase (v x y) = colPhase (v 0 0) + (x : ZMod 3) := by
  have hrx (x y : ℤ) : rowPhase (v x y) = rowPhase (v 0 y) := by
    apply eq_zero_of_unit_period (fun z => rowPhase (v z y)) _ x
    intro z
    simpa only [add_sub_cancel_right] using (ha (z+1) y).phases.1.symm
  have hcy (x y : ℤ) : colPhase (v x y) = colPhase (v x 0) := by
    apply eq_zero_of_unit_period (fun z => colPhase (v x z)) _ y
    intro z
    simpa only [add_sub_cancel_right] using (ha x (z+1)).phases.2.2.2.symm
  have hry (y : ℤ) : rowPhase (v 0 y) - (y : ZMod 3) = rowPhase (v 0 0) := by
    have h := eq_zero_of_unit_period (fun z => rowPhase (v 0 z) - (z : ZMod 3))
      (by
        intro z
        have hs := (ha 0 (z+1)).phases.2.1
        simp only [add_sub_cancel_right] at hs
        rw [← hs]
        push_cast
        ring) y
    simpa using h
  have hcx (x : ℤ) : colPhase (v x 0) - (x : ZMod 3) = colPhase (v 0 0) := by
    have h := eq_zero_of_unit_period (fun z => colPhase (v z 0) - (z : ZMod 3))
      (by
        intro z
        have hs := (ha (z+1) 0).phases.2.2.1
        simp only [add_sub_cancel_right] at hs
        rw [← hs]
        push_cast
        ring) x
    simpa using h
  intro x y
  constructor
  · rw [hrx]
    exact sub_eq_iff_eq_add.mp (hry y)
  · rw [hcy]
    exact sub_eq_iff_eq_add.mp (hcx x)

/-- Among actual action outputs, phase (0,0) singles out the seed role. -/
theorem ActionRoles.role_three_of_phases {a b c : ℕ} (h : ActionRoles a b c)
    (hr : rowPhase c = 0) (hc : colPhase c = 0) : c = 3 := by
  have htwo : (2 : ZMod 3) ≠ 0 := by decide
  rcases h with h | h
  all_goals rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals norm_num [rowPhase, colPhase, roleRow, roleCol, htwo] at *

/-- A single fixed translation aligns every seed in the whole plane.
The translation is computed from the origin's row/column phases. -/
theorem standardRoles_plane_seeds (v : ℤ → ℤ → ℕ)
    (ha : ∀ x y, StandardRoles (v (x-1) y) (v x (y-1)) (v x y)) :
    ∀ x y, v (3*x - (roleCol (v 0 0) : ℤ))
      (3*y - (roleRow (v 0 0) : ℤ)) = 3 := by
  intro x y
  have h := standardRoles_plane_phases v ha
    (3*x - (roleCol (v 0 0) : ℤ)) (3*y - (roleRow (v 0 0) : ℤ))
  apply ActionRoles.role_three_of_phases (Or.inl (ha _ _))
  · rw [h.1]
    simp [rowPhase, show (3 : ZMod 3) = 0 by decide]
  · rw [h.2]
    simp [colPhase, show (3 : ZMod 3) = 0 by decide]

/-- The executable Wang encoder inherits global orientation on its full plane. -/
theorem PeriodicActionTiling.encoded_orientation (ts : NwDeterministicTileSet)
    (a : PeriodicActionTiling (tileSetToCirclife ts).xi) :
    (∀ x y, StandardRoles (a.color (x-1) y % 16)
      (a.color x (y-1) % 16) (a.color x y % 16)) ∨
    (∀ x y, StandardRoles (a.color x (y-1) % 16)
      (a.color (x-1) y % 16) (a.color x y % 16)) :=
  actionRoles_plane_orientation (fun x y => a.color x y % 16)
    (fun x y => xi_actionRoles ts (a.action x y))

end PeriodicDomino.Wang
