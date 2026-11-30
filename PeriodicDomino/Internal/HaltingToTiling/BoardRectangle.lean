module

/-
Rectangle closure for the concrete Figure 9 B alphabet. No assumed geometric
board predicate is used: cardinal ports fill the rectangle, and diagonal
ports force its width and height to agree.
-/
public import PeriodicDomino.Internal.HaltingToTiling.BoardBorderForcing

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.BoardBorderTiles

/-- Local matching on a quadrant, without any assumed border geometry. -/
structure Quadrant (g : ℕ → ℕ → Tile) : Prop where
  horizontal : ∀ x y, Horizontal (g x y) (g (x+1) y)
  vertical : ∀ x y, Vertical (g x y) (g x (y+1))
  diagonal : ∀ x y, Diagonal (g x y) (g (x+1) (y+1))

/-- Content at a positive-coordinate cell; flags indicate the last column/row. -/
def Content : Bool → Bool → Tile → Prop
  | false, false, t => Internal t
  | true, false, t => t = .east
  | false, true, t => t = .south
  | true, true, t => t = .se

instance (r b : Bool) (t : Tile) : Decidable (Content r b t) := by
  cases r <;> cases b <;> unfold Content <;> infer_instance

theorem content_of_ports : ∀ r b t,
    (data t).n = (if r then .tail else .blank) →
    (data t).w = (if b then .head else .blank) → Content r b t := by decide

theorem content_south : ∀ r t, Content r false t →
    (data t).s = (if r then .head else .blank) := by decide

theorem content_east : ∀ b t, Content false b t →
    (data t).e = (if b then .tail else .blank) := by decide

theorem internal_down : ∀ a d, (a = .nw ∨ a = .north ∨ a = .down) →
    Internal d → Diagonal a d → d = .down := by decide

theorem internal_up : ∀ a d, (a = .west ∨ a = .up) →
    Internal d → Diagonal a d → d = .up := by decide

/-- Top and left first-turn boundaries, with distances rather than side lengths. -/
structure FirstTurns (g : ℕ → ℕ → Tile) (w h : ℕ) : Prop where
  width_pos : 0 < w
  height_pos : 0 < h
  origin : g 0 0 = .nw
  top : ∀ x, 0 < x → x ≤ w → g x 0 = if x = w then .ne else .north
  left : ∀ y, 0 < y → y ≤ h → g 0 y = if y = h then .sw else .west

/-- Cardinal ports alone fill all positive cells: internal, E, S, or SE. -/
theorem rectangle_content {g : ℕ → ℕ → Tile} (hg : Quadrant g) {w h : ℕ}
    (hb : FirstTurns g w h) :
    ∀ y, 0 < y → y ≤ h → ∀ x, 0 < x → x ≤ w →
      Content (decide (x = w)) (decide (y = h)) (g x y) := by
  intro y
  induction y with
  | zero => omega
  | succ y ihy =>
    intro hy hyh x
    induction x with
    | zero => omega
    | succ x ihx =>
      intro hx hxw
      have hn : (data (g (x+1) y)).s = (if x+1 = w then .head else .blank) := by
        cases y with
        | zero => rw [hb.top (x+1) (by omega) hxw]; split <;> rfl
        | succ y =>
          have ht := ihy (by omega) (by omega) (x+1) (by omega) hxw
          have ht' : Content (decide (x+1 = w)) false (g (x+1) (y+1)) := by
            simpa [show y+1 ≠ h by omega] using ht
          simpa using content_south _ _ ht'
      have hw : (data (g x (y+1))).e = (if y+1 = h then .tail else .blank) := by
        cases x with
        | zero => rw [hb.left (y+1) (by omega) hyh]; split <;> rfl
        | succ x =>
          have ht := ihx (by omega) (by omega)
          have ht' : Content false (decide (y+1 = h)) (g (x+1) (y+1)) := by
            simpa [show x+1 ≠ w by omega] using ht
          simpa using content_east _ _ ht'
      apply content_of_ports
      · have hv := hg.vertical (x+1) y
        unfold Vertical at hv
        rw [hn] at hv
        by_cases he : x+1 = w <;> simpa [he, dual] using hv
      · have hh := hg.horizontal x (y+1)
        unfold Horizontal at hh
        rw [hw] at hh
        by_cases he : y+1 = h <;> simpa [he, dual] using hh

/-- The diagonal arrows distinguish the two triangular internal regions. -/
theorem rectangle_internal {g : ℕ → ℕ → Tile} (hg : Quadrant g) {w h : ℕ}
    (hb : FirstTurns g w h) :
    ∀ x, 0 < x → x < w → ∀ y, 0 < y → y < h →
      g x y = if y ≤ x then .down else .up := by
  intro x
  induction x with
  | zero => omega
  | succ x ih =>
    intro hx hxw y hy hyh
    obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
    have hi : Internal (g (x+1) (y+1)) := by
      have hh := rectangle_content hg hb (y+1) (by omega) (by omega) (x+1) (by omega) (by omega)
      simpa [show x+1 ≠ w by omega, show y+1 ≠ h by omega, Content] using hh
    have hd := hg.diagonal x y
    cases y with
    | zero =>
      have ha : g x 0 = .nw ∨ g x 0 = .north ∨ g x 0 = .down := by
        by_cases hz : x = 0
        · exact Or.inl (hz ▸ hb.origin)
        · exact Or.inr (Or.inl (by simpa [show x ≠ w by omega] using hb.top x (by omega) (by omega)))
      simpa using internal_down _ _ ha hi hd
    | succ y =>
      cases x with
      | zero =>
        have ha : g 0 (y+1) = .west := by
          simpa [show y+1 ≠ h by omega] using hb.left (y+1) (by omega) (by omega)
        simpa using internal_up _ _ (Or.inl ha) hi hd
      | succ x =>
        have ha := ih (by omega) (by omega) (y+1) (by omega) (by omega)
        by_cases he : y+1 ≤ x+1
        · have ha' : g (x+1) (y+1) = .down := by simpa [he] using ha
          simpa [show y+1+1 ≤ x+1+1 by omega] using internal_down _ _ (Or.inr (Or.inr ha')) hi hd
        · have ha' : g (x+1) (y+1) = .up := by simpa [he] using ha
          simpa [show ¬ y+1+1 ≤ x+1+1 by omega] using internal_up _ _ (Or.inr ha') hi hd

/-- The rectangle must be square. A premature south edge intercepts the
NW/down ray; an overlong east edge makes SE receive a west/up ray. -/
theorem rectangle_square {g : ℕ → ℕ → Tile} (hg : Quadrant g) {w h : ℕ}
    (hb : FirstTurns g w h) : w = h := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb.width_pos)
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb.height_pos)
  apply Nat.le_antisymm
  · by_contra hn
    have hlt : h < w := by omega
    have hs : g (h+1) (h+1) = .south := by
      have hc := rectangle_content hg hb (h+1) (by omega) (by omega) (h+1) (by omega) (by omega)
      simpa [show h ≠ w by omega, Content] using hc
    have hd := hg.diagonal h h
    cases h with
    | zero => rw [hb.origin, hs] at hd; cases hd
    | succ h =>
      have hi : g (h+1) (h+1) = .down := by
        simpa using rectangle_internal hg hb (h+1) (by omega) (by omega) (h+1) (by omega) (by omega)
      rw [hi, hs] at hd
      cases hd
  · by_contra hn
    have hlt : w < h := by omega
    have hs : g (w+1) (h+1) = .se := by
      simpa [Content] using rectangle_content hg hb (h+1) (by omega) (by omega) (w+1) (by omega) (by omega)
    have hd := hg.diagonal w h
    cases w with
    | zero =>
      have hw : g 0 h = .west := by
        simpa using hb.left h (by omega) (by omega)
      rw [hw, hs] at hd
      cases hd
    | succ w =>
      have hi : g (w+1) h = .up := by
        simpa [show ¬ h ≤ w+1 by omega] using
          rectangle_internal hg hb (w+1) (by omega) (by omega) h (by omega) (by omega)
      rw [hi, hs] at hd
      cases hd

/-- Every cell, including all four sides and both triangular interiors,
agrees with the explicit Figure 9 square pattern. -/
theorem rectangle_eq_board {g : ℕ → ℕ → Tile} (hg : Quadrant g) {k : ℕ}
    (hb : FirstTurns g k k) (x y : Fin (k+1)) : g x.val y.val = board x y := by
  have hk : k ≠ 0 := Nat.ne_of_gt hb.width_pos
  have hx : x.val ≤ k := by omega
  have hy : y.val ≤ k := by omega
  by_cases hy0 : y.val = 0
  · by_cases hx0 : x.val = 0
    · simpa [board, hx0, hy0] using hb.origin
    · have ht := hb.top x.val (by omega) hx
      simpa [board, hx0, hy0, show (x.val+1 = k+1) ↔ x.val = k by omega] using ht
  · by_cases hx0 : x.val = 0
    · have ht := hb.left y.val (by omega) hy
      simpa [board, hx0, hy0, show (y.val+1 = k+1) ↔ y.val = k by omega] using ht
    · by_cases hxk : x.val = k
      · have ht := rectangle_content hg hb y.val (by omega) hy x.val (by omega) hx
        by_cases hyk : y.val = k
        · simpa [board, Content, hx0, hy0, hxk, hyk, hk] using ht
        · simpa [board, Content, hx0, hy0, hxk, hyk, hk] using ht
      · by_cases hyk : y.val = k
        · have ht := rectangle_content hg hb y.val (by omega) hy x.val (by omega) hx
          simpa [board, Content, hx0, hy0, hxk, hyk, hk] using ht
        · have ht := rectangle_internal hg hb x.val (by omega) (by omega) y.val (by omega) (by omega)
          simpa [board, hx0, hy0, hxk, hyk] using ht

/-- The SE class is precisely the eastern/southern border, including its
three corner tiles; it never leaks into the computation interior. -/
theorem board_seBorder {k : ℕ} (hk : 0 < k) (x y : Fin (k+1)) :
    SEBorder (board x y) ↔ x.val = k ∨ y.val = k := by
  unfold board
  split_ifs <;> simp_all [SEBorder] <;> omega

theorem board_internal {k : ℕ} (hk : 0 < k) (x y : Fin (k+1)) :
    Internal (board x y) ↔ 0 < x.val ∧ x.val < k ∧ 0 < y.val ∧ y.val < k := by
  unfold board
  split_ifs <;> simp_all [Internal]
  all_goals
    have hz : (0 : Fin (k+1)).val = 0 := rfl
    omega

end PeriodicDomino.Internal.HaltingToTiling.BoardBorderTiles
