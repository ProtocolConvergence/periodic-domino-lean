module

public import PeriodicDomino.Internal.Encoding
public import PeriodicDomino.Internal.ActionTiling

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Wang
open PeriodicDomino.Internal

/-- Row of an output role in the standard macro tile. -/
def roleRow : ℕ → ℕ
  | 3 | 4 | 1 => 0
  | 5 | 8 | 7 => 1
  | _ => 2

/-- Column of an output role in the standard macro tile. -/
def roleCol : ℕ → ℕ
  | 3 | 5 | 2 => 0
  | 4 | 8 | 6 => 1
  | _ => 2

theorem StandardRoles.coordinates {a b c : ℕ} (h : StandardRoles a b c) :
    roleRow a = roleRow c ∧ roleRow b ≠ roleRow c ∧
      roleCol b = roleCol c ∧ roleCol a ≠ roleCol c := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals decide

/-- The three overlapping actions in a sequential recurrence form a diamond.
Its orientation cannot change between consecutive stream positions. -/
theorem ActionRoles.diamond_orientation {a b c d f g : ℕ}
    (h : ActionRoles b d c) (hprev : ActionRoles f a b) (hfar : ActionRoles a g d) :
    StandardRoles b d c ↔ StandardRoles f a b := by
  simp only [ActionRoles, StandardRoles] at h
  rcases h with h | h
  all_goals rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals simp_all [ActionRoles, StandardRoles]
  all_goals omega

/-- A one-step periodic integer function is constant. -/
theorem eq_zero_of_unit_period {α : Type} (f : ℤ → α)
    (hp : ∀ k, f (k+1) = f k) (k : ℤ) : f k = f 0 := by
  have h := periodic_int_mod f 1 hp k
  simpa using h.symm

end PeriodicDomino.Wang
