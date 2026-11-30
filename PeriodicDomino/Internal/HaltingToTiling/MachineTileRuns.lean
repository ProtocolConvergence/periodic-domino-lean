module

/-
Finite computation / raw staircase-patch equivalence for the Figure 12 tiles.
Right padding supplies finite workspace; north-merging rows are stuttering
steps. This does not assert square-board forcing or periodic tilability.
-/
public import PeriodicDomino.Internal.HaltingToTiling.MachineTileFrontiers

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.MachineTileRows

open Turing MachineTiles

variable {Γ Q : Type} [Inhabited Γ]

/-- Stored-row-only semantics. On the normalized source this is definitionally
`NormalizedTables.TableStep`, including the absolute head position. -/
def CommandStep (rows : List (Command Γ Q)) (c d : LocatedMachine.Cfg Γ Q) : Prop :=
  ∃ v, (c.2.q, c.2.Tape.head, v) ∈ rows ∧ execute v c = d

theorem advance_projects {rows : List (Command Γ Q)} {c d : Config Γ Q}
    (h : Advance rows c d) :
    interpret d = interpret c ∨ CommandStep rows (interpret c) (interpret d) := by
  rcases advance_semantics h with ⟨_, he⟩ | ⟨v, hv, he⟩
  · exact Or.inl he
  · right
    refine ⟨v, ?_, he.symm⟩
    simpa [interpret, Tape.mk₂] using hv

theorem advance_reaches_projects {rows : List (Command Γ Q)} {c d : Config Γ Q}
    (h : Relation.ReflTransGen (Advance rows) c d) :
    Relation.ReflTransGen (CommandStep rows) (interpret c) (interpret d) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    rcases advance_projects hs with he | he
    · rw [he]; exact ih
    · exact ih.tail he

theorem row_reaches_projects {rows : List (Command Γ Q)} (hf : Functional rows)
    {c d : Config Γ Q}
    (h : Relation.ReflTransGen (RowStep rows) (encode c) (encode d)) :
    Relation.ReflTransGen (CommandStep rows) (interpret c) (interpret d) :=
  advance_reaches_projects ((row_reaches_iff hf).mp h)

/-- Add blank workspace at the far right without changing the represented tape. -/
def pad (n : ℕ) (c : Config Γ Q) : Config Γ Q :=
  {c with right := c.right ++ List.replicate n default}

theorem pad_zero (c : Config Γ Q) : pad 0 c = c := by simp [pad]

theorem pad_add (m n : ℕ) (c : Config Γ Q) : pad n (pad m c) = pad (m + n) c := by
  simp only [pad, List.replicate_add, List.append_assoc]

private theorem mk_append_blanks (l : List Γ) (n : ℕ) :
    ListBlank.mk (l ++ List.replicate n default) = ListBlank.mk l :=
  Quotient.sound' (Or.inr ⟨n, rfl⟩)

theorem interpret_pad (n : ℕ) (c : Config Γ Q) : interpret (pad n c) = interpret c := by
  simp only [interpret, pad, Tape.mk₂]
  rw [show ListBlank.mk (c.symbol :: (c.right ++ List.replicate n default)) =
    ListBlank.mk (c.symbol :: c.right) from mk_append_blanks (c.symbol :: c.right) n]

theorem pad_advance {rows : List (Command Γ Q)} {c d : Config Γ Q}
    (n : ℕ) (h : Advance rows c d) : Advance rows (pad n c) (pad n d) := by
  cases h with
  | stay hm => exact .stay hm
  | right hm => exact .right hm
  | left hm => exact .left hm
  | leftBoundary hm => exact .leftBoundary hm
  | merge => exact .merge

theorem pad_reaches {rows : List (Command Γ Q)} {c d : Config Γ Q}
    (n : ℕ) (h : Relation.ReflTransGen (Advance rows) c d) :
    Relation.ReflTransGen (Advance rows) (pad n c) (pad n d) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (pad_advance n hs)

/-- Finish a pending left-move merge without advancing the source machine. -/
theorem ready (rows : List (Command Γ Q)) (c : Config Γ Q) :
    ∃ d, Relation.ReflTransGen (Advance rows) c d ∧ d.mode = .corner ∧
      interpret d = interpret c := by
  rcases c with ⟨y, l, a, r, q, mode⟩
  cases mode with
  | corner => exact ⟨_, .refl, rfl, rfl⟩
  | north => exact ⟨_, Relation.ReflTransGen.single .merge, rfl, merge_interpret y l r a q⟩

/-- A stored command has an actual tile-row realization when one right-hand
cell is available. Padding below supplies that cell, even at a blank boundary. -/
theorem command_advance {rows : List (Command Γ Q)} (hf : Functional rows)
    (c : Config Γ Q) (hm : c.mode = .corner) (hr : c.right ≠ [])
    {v : Q × Γ × Option Bool} (hv : (c.state, c.symbol, v) ∈ rows) :
    ∃ d, Advance rows c d ∧ interpret d = execute v (interpret c) := by
  have hex : ∃ d, Advance rows c d := by
    rcases c with ⟨y, l, a, r, q, mode⟩
    cases mode with
    | north => cases hm
    | corner =>
      rcases v with ⟨q', b, dir⟩
      cases dir with
      | none => exact ⟨_, .stay hv⟩
      | some dir =>
        cases dir with
        | false =>
          cases l using List.reverseRecOn with
          | nil => exact ⟨_, .leftBoundary hv⟩
          | append_singleton l s => exact ⟨_, .left hv⟩
        | true =>
          cases r with
          | nil => exact (hr rfl).elim
          | cons s r => exact ⟨_, .right hv⟩
  obtain ⟨d, hd⟩ := hex
  refine ⟨d, hd, ?_⟩
  rcases advance_semantics hd with ⟨hm', _⟩ | ⟨w, hw, he⟩
  · rw [hm] at hm'; cases hm'
  · rw [hf hw hv] at he
    exact he

/-- Every finite stored-row computation fits some finite staircase patch.
The induction pads the whole preceding patch, not just the latest row. -/
theorem command_reaches_lift {rows : List (Command Γ Q)} (hf : Functional rows)
    {c : Config Γ Q} {target : LocatedMachine.Cfg Γ Q}
    (h : Relation.ReflTransGen (CommandStep rows) (interpret c) target) :
    ∃ n d, Relation.ReflTransGen (Advance rows) (pad n c) d ∧ interpret d = target := by
  induction h with
  | refl => exact ⟨0, c, by rw [pad_zero], rfl⟩
  | @tail b target _ hs ih =>
    obtain ⟨n, d, hd, he⟩ := ih
    obtain ⟨r, hready, hm, her⟩ := ready rows d
    have her' : interpret r = b := her.trans he
    rw [← her'] at hs
    obtain ⟨v, hv, hvtarget⟩ := hs
    have hv' : ((pad 1 r).state, (pad 1 r).symbol, v) ∈ rows := by
      simpa [interpret, Tape.mk₂, pad] using hv
    obtain ⟨e, hstep, he'⟩ := command_advance hf (pad 1 r) hm (by simp [pad]) hv'
    refine ⟨n + 1, e, ?_, ?_⟩
    · simpa only [pad_add] using (pad_reaches 1 (hd.trans hready)).tail hstep
    · exact he'.trans (by rw [interpret_pad]; exact hvtarget)

/-- The finite-patch equivalence uses only raw tile strips in its right side.
The endpoint is ready (no unfinished north signal), with the exact source
state, tape, and absolute head coordinate. -/
theorem finite_patch_iff {rows : List (Command Γ Q)} (hf : Functional rows)
    (c : Config Γ Q) (target : LocatedMachine.Cfg Γ Q) :
    Relation.ReflTransGen (CommandStep rows) (interpret c) target ↔
      ∃ n d, d.mode = .corner ∧ interpret d = target ∧
        Relation.ReflTransGen (RowStep rows) (encode (pad n c)) (encode d) := by
  constructor
  · intro h
    obtain ⟨n, d, hd, he⟩ := command_reaches_lift hf h
    obtain ⟨r, hr, hm, her⟩ := ready rows d
    exact ⟨n, r, hm, her.trans he, (row_reaches_iff hf).mpr (hd.trans hr)⟩
  · rintro ⟨n, d, _, he, hr⟩
    have hp := row_reaches_projects hf hr
    rwa [interpret_pad, he] at hp

namespace Normalized

open TapeCleanup QuiescentNormalization

variable {Γ' Q' : Type}

/-- Blank initialized machine frontier before any tile has been placed. -/
def start : Config (Cell Γ') (State Q') := ⟨0, [], default, [], .init, .corner⟩

theorem interpret_start : interpret (start : Config (Cell Γ') (State Q')) = initial := rfl

/-- Finite raw staircase patches with initialized blank top and final blank,
origin, quiescent-state endpoint. Not a square-board or periodic predicate. -/
def AcceptingPatch (rows : List (NormalizedTables.Row Γ' Q')) : Prop :=
  ∃ n d, d.mode = .corner ∧ interpret d = final ∧
    Relation.ReflTransGen (RowStep rows) (encode (pad n start)) (encode d)

theorem acceptingPatch_iff {rows : List (NormalizedTables.Row Γ' Q')}
    (hf : Functional rows) : AcceptingPatch rows ↔ NormalizedTables.Accepts rows := by
  exact (finite_patch_iff hf start final).symm

namespace Universal

open UniversalMachine

theorem code_functional (c : Nat.Partrec.Code) :
    Functional (NormalizedTables.Universal.codeToTable c) := by
  unfold NormalizedTables.Universal.codeToTable NormalizedTables.Prefix.sourceTable
  exact normalized_functional _ _ _

theorem code_correct (c : Nat.Partrec.Code) :
    (c.eval 0).Dom ↔ AcceptingPatch (NormalizedTables.Universal.codeToTable c) :=
  (NormalizedTables.Universal.code_correct c).trans (acceptingPatch_iff (code_functional c)).symm

end Universal
end Normalized
end PeriodicDomino.Internal.HaltingToTiling.MachineTileRows
