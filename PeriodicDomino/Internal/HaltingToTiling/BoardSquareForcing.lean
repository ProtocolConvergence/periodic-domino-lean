module

/-
A NW corner in any finite rectangular B torus forces an entire closed square.
The first turns exist because a straight edge cannot pass back through its
origin. BoardRectangle proves closure and equality of the side lengths.
-/
public import PeriodicDomino.Internal.HaltingToTiling.BoardRectangle
public import Mathlib.Algebra.Ring.Fin

@[expose] public section

set_option autoImplicit false

open scoped Fin.CommRing

namespace PeriodicDomino.Internal.HaltingToTiling.BoardBorderTiles

/-- A finite returning path that starts with one tile and continues through
middle tiles has a first terminal tile, strictly before it returns. -/
theorem first_terminal {α : Type} [DecidableEq α] {f : ℕ → α} {start middle stop : α}
    {p : ℕ} (hp : 0 < p) (hsm : start ≠ middle) (hst : start ≠ stop)
    (h0 : f 0 = start) (hperiod : f p = start)
    (hstep : ∀ i, f i = start ∨ f i = middle → f (i+1) = middle ∨ f (i+1) = stop) :
    ∃ k, 0 < k ∧ k < p ∧ f k = stop ∧ ∀ i, 0 < i → i < k → f i = middle := by
  have hex : ∃ i, f (i+1) ≠ middle := ⟨p-1, by
    rw [Nat.sub_add_cancel hp, hperiod]
    exact hsm⟩
  let j := Nat.find hex
  have hlast : f (j+1) ≠ middle := Nat.find_spec hex
  have hbound : j ≤ p-1 := Nat.find_min' hex (by
    rw [Nat.sub_add_cancel hp, hperiod]
    exact hsm)
  have hprefix : ∀ i, 0 < i → i < j+1 → f i = middle := by
    intro i hi hij
    have hn := Nat.find_min hex (show i-1 < j by omega)
    rw [Nat.sub_add_cancel hi] at hn
    exact not_not.mp hn
  have hprev : f j = start ∨ f j = middle := by
    by_cases hz : j = 0
    · exact Or.inl (hz ▸ h0)
    · exact Or.inr (hprefix j (by omega) (by omega))
  have ht : f (j+1) = stop := (hstep j hprev).resolve_left hlast
  have hne : j+1 ≠ p := by
    intro he
    rw [he, hperiod] at ht
    exact hst ht
  exact ⟨j+1, by omega, by omega, ht, hprefix⟩

theorem north_successor : ∀ a b, (a = .nw ∨ a = .north) →
    Horizontal a b → b = .north ∨ b = .ne := by decide

theorem west_successor : ∀ a b, (a = .nw ∨ a = .west) →
    Vertical a b → b = .west ∨ b = .sw := by decide

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Natural coordinates based at a chosen torus position; no injectivity of
the entire lift is assumed. The extracted board is shorter than both periods. -/
def lift (g : Fin m → Fin n → Tile) (x : Fin m) (y : Fin n) : ℕ → ℕ → Tile :=
  fun i j => g (x + (Nat.cast i : Fin m)) (y + (Nat.cast j : Fin n))

theorem lift_quadrant {g : Fin m → Fin n → Tile} (hg : Toroidal g) (x y) : Quadrant (lift g x y) := by
  constructor
  · intro i j
    simpa [lift, Nat.cast_add, add_assoc] using (hg (x+(Nat.cast i : Fin m)) (y+(Nat.cast j : Fin n))).1
  · intro i j
    simpa [lift, Nat.cast_add, add_assoc] using (hg (x+(Nat.cast i : Fin m)) (y+(Nat.cast j : Fin n))).2.1
  · intro i j
    simpa [lift, Nat.cast_add, add_assoc] using (hg (x+(Nat.cast i : Fin m)) (y+(Nat.cast j : Fin n))).2.2

/-- The first NE and SW turns occur before either coordinate wraps. -/
theorem nw_first_turns {g : Fin m → Fin n → Tile} (hg : Toroidal g)
    {x : Fin m} {y : Fin n} (ho : g x y = .nw) :
    ∃ w h, w < m ∧ h < n ∧ FirstTurns (lift g x y) w h := by
  have hq := lift_quadrant hg x y
  have h0 : lift g x y 0 0 = .nw := by simpa [lift] using ho
  have hp : lift g x y m 0 = .nw := by simpa [lift] using ho
  have hp' : lift g x y 0 n = .nw := by simpa [lift] using ho
  obtain ⟨w, hw, hwm, hne, htop⟩ := first_terminal
    (f := fun i => lift g x y i 0) (NeZero.pos m)
    (by decide : Tile.nw ≠ .north) (by decide : Tile.nw ≠ .ne) h0 hp
    (fun i hi => north_successor _ _ hi (hq.horizontal i 0))
  obtain ⟨h, hh, hhn, hsw, hleft⟩ := first_terminal
    (f := fun j => lift g x y 0 j) (NeZero.pos n)
    (by decide : Tile.nw ≠ .west) (by decide : Tile.nw ≠ .sw) h0 hp'
    (fun j hj => west_successor _ _ hj (hq.vertical 0 j))
  refine ⟨w, h, hwm, hhn, hw, hh, h0, ?_, ?_⟩
  · intro i hi hiw
    by_cases he : i = w
    · simpa [he] using hne
    · simpa [he] using htop i hi (by omega)
  · intro j hj hjh
    by_cases he : j = h
    · simpa [he] using hsw
    · simpa [he] using hleft j hj (by omega)

/-- The bounded coordinate windows used for extraction have no seam aliasing. -/
theorem window_injective {k : ℕ} (hk : k < n) (x : Fin n) :
    Function.Injective (fun u : Fin (k+1) => x + (Nat.cast u.val : Fin n)) := by
  intro u v he
  have hh := congrArg Fin.val (add_left_cancel he)
  change u.val % n = v.val % n at hh
  rw [Nat.mod_eq_of_lt (by omega : u.val < n), Nat.mod_eq_of_lt (by omega : v.val < n)] at hh
  exact Fin.ext hh

/-- A complete square, including corners, sides, and the exact down/up
interior triangles, is extracted from the given NW corner. -/
theorem nw_forces_square {g : Fin m → Fin n → Tile} (hg : Toroidal g)
    {x : Fin m} {y : Fin n} (ho : g x y = .nw) :
    ∃ k, 0 < k ∧ k < m ∧ k < n ∧
      ∀ u v : Fin (k+1), lift g x y u.val v.val = board u v := by
  obtain ⟨w, h, hwm, hhn, hb⟩ := nw_first_turns hg ho
  have he := rectangle_square (lift_quadrant hg x y) hb
  subst h
  exact ⟨w, hb.width_pos, hwm, hhn, rectangle_eq_board (lift_quadrant hg x y) hb⟩

theorem border_forces_square {g : Fin m → Fin n → Tile} (hg : Toroidal g)
    (hb : ∃ x y, ¬ Internal (g x y)) :
    ∃ x y k, 0 < k ∧ k < m ∧ k < n ∧
      ∀ u v : Fin (k+1), lift g x y u.val v.val = board u v := by
  obtain ⟨x, y, ho⟩ := border_forces_nw hg hb
  exact ⟨x, y, nw_forces_square hg ho⟩

end PeriodicDomino.Internal.HaltingToTiling.BoardBorderTiles
