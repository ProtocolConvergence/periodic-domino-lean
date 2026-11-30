module

/-
Extract machine configurations from raw tile-row frontiers. The raw relation
contains only strips and geometric boundary matching, not a hidden machine-run
certificate. Determinism and the actual six tile rules recover the run.
-/
public import PeriodicDomino.Internal.HaltingToTiling.MachineTileRows

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.MachineTileRows

open Turing MachineTiles

variable {Γ Q : Type}

@[ext] structure Frontier (Γ Q : Type) where
  row : ℕ
  corners : List (Corner Γ Q)
  north : List (Option Q)

def encode (c : Config Γ Q) : Frontier Γ Q := ⟨c.row, corners c, north c⟩

/-- Scan the first head token; invalid frontiers need not decode. -/
def scan (y : ℕ) : List (Corner Γ Q) → List (Option Q) → Option (Config Γ Q)
  | (a, some q) :: cs, _ :: _ => some ⟨y, [], a, cs.map Prod.fst, q, .corner⟩
  | (a, none) :: cs, some q :: _ => some ⟨y, [], a, cs.map Prod.fst, q, .north⟩
  | (a, none) :: cs, none :: ns =>
      (scan y cs ns).map fun c => {c with left := a :: c.left}
  | _, _ => none

def decode (f : Frontier Γ Q) : Option (Config Γ Q) := scan f.row f.corners f.north

private theorem scan_prefix (y : ℕ) (l : List Γ) (cs : List (Corner Γ Q)) (ns : List (Option Q)) :
    scan y (plain l ++ cs) (quiet l ++ ns) =
      (scan y cs ns).map (fun c => {c with left := l ++ c.left}) := by
  induction l with
  | nil =>
    change scan y cs ns = (scan y cs ns).map id
    simp
  | cons a l ih =>
    change ((scan y (plain l ++ cs) (quiet l ++ ns)).map
      fun c => {c with left := a :: c.left}) =
      (scan y cs ns).map (fun c => {c with left := a :: (l ++ c.left)})
    rw [ih, Option.map_map]
    rfl

theorem decode_encode (c : Config Γ Q) : decode (encode c) = some c := by
  rcases c with ⟨y, l, a, r, q, mode⟩
  cases mode <;> simp [decode, encode, corners, north, List.append_assoc] <;>
    rw [scan_prefix] <;> simp [scan, plain, Function.comp_def]

theorem encode_injective : Function.Injective (encode : Config Γ Q → Frontier Γ Q) := by
  intro c d h
  exact Option.some.inj (by simpa only [decode_encode] using congrArg decode h)

variable [Inhabited Γ]

/-- A raw row of tiles, with no prescribed head position or machine command. -/
def RowStep (rows : List (Command Γ Q)) (f g : Frontier Γ Q) : Prop :=
  ∃ out south, Strip rows f.corners f.north none out south none ∧
    g.corners = (default, none) :: out ∧ g.north = south ++ [none] ∧ g.row = f.row + 1

theorem fits_iff_rowStep {rows : List (Command Γ Q)} {c d : Config Γ Q} :
    Fits rows c d ↔ RowStep rows (encode c) (encode d) := Iff.rfl

/-- Existence of a raw strip forces an available machine command (or a merge).
In particular the finite eastern boundary cannot swallow a right-moving head. -/
theorem advance_exists {rows : List (Command Γ Q)} (hf : Functional rows)
    (c : Config Γ Q) {out : List (Corner Γ Q)} {south : List (Option Q)}
    (h : Strip rows (corners c) (north c) none out south none) :
    ∃ d, Advance rows c d := by
  rcases c with ⟨y, l, a, r, q, mode⟩
  cases mode with
  | north => exact ⟨_, .merge⟩
  | corner =>
    obtain ⟨⟨q', b, dir⟩, hm⟩ := corner_strip_command l r h
    cases dir with
    | none => exact ⟨_, .stay hm⟩
    | some dir =>
      cases dir with
      | false =>
        cases l using List.reverseRecOn with
        | nil => exact ⟨_, .leftBoundary hm⟩
        | append_singleton l s => exact ⟨_, .left hm⟩
      | true =>
        cases r with
        | nil => exact (no_right_escape hf hm l h).elim
        | cons s r => exact ⟨_, .right hm⟩

/-- Completeness for one raw row: all its outputs are the encoded successor.
This is an extraction theorem, not just construction of a convenient tiling. -/
theorem rowStep_complete {rows : List (Command Γ Q)} (hf : Functional rows)
    {c : Config Γ Q} {g : Frontier Γ Q} (h : RowStep rows (encode c) g) :
    ∃ d, Advance rows c d ∧ encode d = g := by
  obtain ⟨out, south, hs, hgc, hgn, hgy⟩ := h
  obtain ⟨d, hd⟩ := advance_exists hf c hs
  obtain ⟨out', south', hs', hdc, hdn, hdy⟩ := advance_fits hd
  obtain ⟨rfl, rfl, _⟩ := strip_deterministic hf hs' hs
  refine ⟨d, hd, ?_⟩
  apply Frontier.ext
  · exact hdy.trans hgy.symm
  · exact hdc.trans hgc.symm
  · exact hdn.trans hgn.symm

theorem fits_iff_advance {rows : List (Command Γ Q)} (hf : Functional rows)
    {c d : Config Γ Q} : Fits rows c d ↔ Advance rows c d := by
  constructor
  · intro h
    obtain ⟨d', hd, he⟩ := rowStep_complete hf (c := c) (g := encode d) h
    have := encode_injective he
    subst d'
    exact hd
  · exact advance_fits

theorem row_reaches_lift {rows : List (Command Γ Q)} (hf : Functional rows)
    {c : Config Γ Q} {g : Frontier Γ Q}
    (h : Relation.ReflTransGen (RowStep rows) (encode c) g) :
    ∃ d, Relation.ReflTransGen (Advance rows) c d ∧ encode d = g := by
  induction h with
  | refl => exact ⟨c, .refl, rfl⟩
  | tail _ hs ih =>
    obtain ⟨d, hd, he⟩ := ih
    rw [← he] at hs
    obtain ⟨e, ha, he'⟩ := rowStep_complete hf hs
    exact ⟨e, hd.tail ha, he'⟩

theorem row_reaches_iff {rows : List (Command Γ Q)} (hf : Functional rows)
    {c d : Config Γ Q} :
    Relation.ReflTransGen (RowStep rows) (encode c) (encode d) ↔
      Relation.ReflTransGen (Advance rows) c d := by
  constructor
  · intro h
    obtain ⟨d', hd, he⟩ := row_reaches_lift hf h
    have := encode_injective he
    subst d'
    exact hd
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (advance_fits hs)

end PeriodicDomino.Internal.HaltingToTiling.MachineTileRows
