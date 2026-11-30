module

/-
Square-completion geometry: strict head progress, untouched diagonal suffixes,
and concrete blank endpoints. No scaffold or periodic forcing is assumed.
-/
public import PeriodicDomino.Internal.HaltingToTiling.MachineTileRuns

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.MachineTileRows

open Turing MachineTiles

variable {Γ Q : Type} [Inhabited Γ]

/-- A pending north merge is halfway between successive corner columns. -/
def rank (c : Config Γ Q) : ℕ :=
  2 * c.left.length + if c.mode = .north then 1 else 0

def word (c : Config Γ Q) : List Γ := c.left ++ c.symbol :: c.right

theorem advance_rank {rows : List (Command Γ Q)} {c d : Config Γ Q}
    (h : Advance rows c d) : rank c < rank d := by
  cases h <;> simp [rank] <;> omega

theorem reaches_rank {rows : List (Command Γ Q)} {c d : Config Γ Q}
    (h : Relation.ReflTransGen (Advance rows) c d) : rank c ≤ rank d := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans (Nat.le_of_lt (advance_rank hs))

/-- Any earlier frontier is strictly west of a ready endpoint's head. -/
theorem head_column_strict {rows : List (Command Γ Q)} {c d : Config Γ Q}
    (h : Relation.TransGen (Advance rows) c d) (hm : d.mode = .corner) :
    c.left.length < d.left.length := by
  have hr : rank c < rank d := by
    clear hm
    induction h with
    | single hs => exact advance_rank hs
    | tail _ hs ih => exact ih.trans (advance_rank hs)
  simp only [rank, hm, reduceCtorEq, ↓reduceIte, Nat.add_zero] at hr
  split_ifs at hr <;> omega

/-- A row changes at most its headed symbol, then shifts all symbols right. -/
theorem advance_word {rows : List (Command Γ Q)} {c d : Config Γ Q}
    (h : Advance rows c d) : ∃ b, word d = default :: (c.left ++ b :: c.right) := by
  cases h <;> simp [word, List.append_assoc]

/-- A cell east of the head is transported diagonally without being changed. -/
theorem advance_drop {rows : List (Command Γ Q)} {c d : Config Γ Q}
    (h : Advance rows c d) {k : ℕ} (hk : c.left.length < k) :
    (word d).drop (k + 1) = (word c).drop k := by
  obtain ⟨b, hb⟩ := advance_word h
  rw [hb]
  simp only [List.drop_succ_cons, word, List.drop_append]
  have hl : c.left.drop k = [] := List.drop_eq_nil_of_le (by omega)
  rw [hl]
  have he : k - c.left.length = (k - c.left.length - 1) + 1 := by omega
  rw [he]
  simp only [List.drop_succ_cons, List.nil_append]

/-- The rank bound applies to the entire run. At the final corner it permits
head column `k`, but no preceding row can write at or east of `k`. -/
theorem reaches_drop {rows : List (Command Γ Q)} {c d : Config Γ Q}
    (h : Relation.ReflTransGen (Advance rows) c d) {k : ℕ} (hk : rank d ≤ 2 * k) :
    (word d).drop (k + (d.row - c.row)) = (word c).drop k := by
  induction h with
  | refl => simp
  | @tail b d hr hs ih =>
    have hrank := advance_rank hs
    have hb : rank b ≤ 2 * k := by omega
    have hc : b.left.length < k := by
      unfold rank at hrank hk
      split_ifs at hrank hk <;> omega
    have hy := (advance_geometry hs).1
    have hy' := (reaches_geometry hr).1
    rw [show k + (d.row - c.row) = (k + (b.row - c.row)) + 1 by omega,
      advance_drop hs (by omega), ih hb]

theorem listBlank_eq_nil_iff (l : List Γ) :
    ListBlank.mk l = ListBlank.mk [] ↔ l = List.replicate l.length default := by
  constructor
  · intro h
    have hr : BlankRel l [] := Quotient.exact' h
    rcases hr with ⟨n, hn⟩ | ⟨n, hn⟩
    · have hl : l = [] := List.length_eq_zero_iff.mp (by
        have hh := congrArg List.length hn
        simp only [List.length_nil, List.length_append, List.length_replicate] at hh
        omega)
      simp [hl]
    · simp only [List.nil_append] at hn
      rw [hn]
      simp
  · intro h
    exact Quotient.sound' (Or.inr ⟨l.length, by simpa using h⟩)

/-- Blank tape equality has an explicit finite-list meaning; padding does not
hide a nonblank symbol in either half-tape. -/
theorem tape_blank_iff (c : Config Γ Q) :
    (interpret c).2.Tape = Tape.mk₁ [] ↔
      c.left = List.replicate c.left.length default ∧ c.symbol = default ∧
      c.right = List.replicate c.right.length default := by
  constructor
  · intro h
    have hl : ListBlank.mk c.left.reverse = ListBlank.mk [] := congrArg Tape.left h
    have ha : c.symbol = default := congrArg Tape.head h
    have hr : ListBlank.mk c.right = ListBlank.mk [] := congrArg Tape.right h
    have hl' := (listBlank_eq_nil_iff _).mp hl
    have hl'' := congrArg List.reverse hl'
    exact ⟨by simpa using hl'', ha, (listBlank_eq_nil_iff _).mp hr⟩
  · rintro ⟨hl, ha, hr⟩
    have hl' : ListBlank.mk c.left.reverse = ListBlank.mk [] :=
      (listBlank_eq_nil_iff _).mpr (by
        simpa only [List.reverse_replicate, List.length_reverse] using congrArg List.reverse hl)
    have hr' : ListBlank.mk c.right = ListBlank.mk [] := (listBlank_eq_nil_iff _).mpr hr
    change Tape.mk' (ListBlank.mk c.left.reverse) (ListBlank.mk (c.symbol :: c.right)) = _
    rw [← ListBlank.cons_mk, hl', hr', ha]
    rfl

theorem word_blank {c : Config Γ Q} (h : (interpret c).2.Tape = Tape.mk₁ []) :
    word c = List.replicate (word c).length default := by
  obtain ⟨hl, ha, hr⟩ := (tape_blank_iff c).mp h
  simp only [word, List.length_append, List.length_cons]
  rw [hl, ha, hr]
  simp only [List.length_replicate, List.replicate_add, List.replicate_succ]

/-- Blank final tape and a bound on the final head imply blank symbols in the
entire earlier eastern suffix. This is backward propagation, not an assumption
that every intermediate tape is blank. -/
theorem eastern_symbols_blank {rows : List (Command Γ Q)} {c d : Config Γ Q}
    (h : Relation.ReflTransGen (Advance rows) c d) {k : ℕ} (hk : rank d ≤ 2 * k)
    (ht : (interpret d).2.Tape = Tape.mk₁ []) :
    (word c).drop k = List.replicate ((word c).length - k) default := by
  have he := reaches_drop h hk
  rw [word_blank ht, List.drop_replicate] at he
  have hl := congrArg List.length he
  simp only [List.length_replicate, List.length_drop] at hl
  rw [hl] at he
  exact he.symm

omit [Inhabited Γ] in
theorem corners_drop {c : Config Γ Q} {k : ℕ} (hk : c.left.length < k) :
    (corners c).drop k = plain ((word c).drop k) := by
  have hl : c.left.drop k = [] := List.drop_eq_nil_of_le (by omega)
  have he : k - c.left.length = (k - c.left.length - 1) + 1 := by omega
  simp only [corners, word, plain, List.append_assoc, List.singleton_append,
    List.drop_append, List.length_map, ← List.map_drop]
  rw [hl, he]
  simp only [List.map_nil, List.nil_append, List.drop_succ_cons, ← List.map_drop]

theorem eastern_corners_blank {rows : List (Command Γ Q)} {c d : Config Γ Q}
    (h : Relation.ReflTransGen (Advance rows) c d) {k : ℕ} (hc : c.left.length < k)
    (hk : rank d ≤ 2 * k) (ht : (interpret d).2.Tape = Tape.mk₁ []) :
    (corners c).drop k = List.replicate ((corners c).length - k) (default, none) := by
  rw [corners_drop hc, eastern_symbols_blank h hk ht]
  simp [plain, word, corners, List.length_append]

omit [Inhabited Γ] in
theorem north_corner_eq (c : Config Γ Q) (hm : c.mode = .corner) :
    north c = List.replicate (corners c).length none := by
  simp [north, corners, quiet, plain, hm, List.replicate_add, List.replicate_succ,
    List.append_assoc]

theorem reaches_same_row {rows : List (Command Γ Q)} {c d : Config Γ Q}
    (h : Relation.ReflTransGen (Advance rows) c d) (hy : d.row = c.row) : d = c := by
  induction h with
  | refl => rfl
  | tail hr hs _ =>
    have h₁ := (reaches_geometry hr).1
    have h₂ := (advance_geometry hs).1
    omega

end PeriodicDomino.Internal.HaltingToTiling.MachineTileRows
