module

/-
Pad genuine square tile boards by a blank eastern column and a quiescent
southern row. This aligns accepting squares with the scaffold's 2^n - 2
interior dimensions, without assuming or constructing that scaffold.
-/
public import PeriodicDomino.Internal.HaltingToTiling.MachineTileSquareCompletion

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.MachineTileSquares

open MachineTiles MachineTileRows MachineTileFinitePatches

variable {Γ Q : Type} [Inhabited Γ]

def eastPad (f : Frontier Γ Q) : Frontier Γ Q :=
  ⟨f.row, f.corners ++ [(default, none)], f.north ++ [none]⟩

def idle (q : Q) : Tile Γ Q := ((default, some q), none, none, (default, some q), none, none)

theorem eastPad_row {ts : List (Tile Γ Q)}
    (hb : MachineTileAlphabet.copy (default : Γ) ∈ ts)
    {f g : Frontier Γ Q} (h : Row ts f g) : Row ts (eastPad f) (eastPad g) := by
  obtain ⟨input, out, ss, hi, hs, ho, hn, hy⟩ := h
  refine ⟨input ++ [(default, none)], out ++ [(default, none)], ss ++ [none], ?_,
    paletteStrip_append hs (blank_strip hb 1), ?_, ?_, hy⟩
  · simp only [eastPad, hi]
  · simp only [eastPad, ho, List.cons_append]
  · simp only [eastPad, hn]

theorem eastPad_reaches {ts : List (Tile Γ Q)}
    (hb : MachineTileAlphabet.copy (default : Γ) ∈ ts)
    {f g : Frontier Γ Q} (h : Relation.ReflTransGen (Row ts) f g) :
    Relation.ReflTransGen (Row ts) (eastPad f) (eastPad g) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (eastPad_row hb hs)

theorem eastPad_top (k : ℕ) (q : Q) : eastPad (top k q : Frontier Γ Q) = top (k + 1) q := by
  simp [eastPad, top, List.replicate_succ', List.cons_append]

theorem idle_row {ts : List (Tile Γ Q)}
    (hb : MachineTileAlphabet.copy (default : Γ) ∈ ts) {q : Q} (hq : idle q ∈ ts) (k : ℕ) :
    Row ts (eastPad (bottom k q)) (bottom (k + 1) q) := by
  refine ⟨List.replicate k (default, none) ++ [(default, some q)],
    List.replicate k (default, none) ++ [(default, some q)], List.replicate k none ++ [none],
    rfl, paletteStrip_append (blank_strip hb k) (.cons hq (.nil _)), ?_, ?_, rfl⟩
  · simp only [bottom, List.replicate_succ, List.cons_append]
  · simp only [bottom, List.replicate_succ']

theorem square_succ {ts : List (Tile Γ Q)}
    (hb : MachineTileAlphabet.copy (default : Γ) ∈ ts) {qi qf : Q} (hq : idle qf ∈ ts)
    {k : ℕ} (h : Square ts qi qf k) : Square ts qi qf (k + 1) := by
  refine ⟨by omega, ?_⟩
  have hr := (eastPad_reaches hb h.2).tail (idle_row hb hq k)
  rwa [eastPad_top] at hr

theorem square_add {ts : List (Tile Γ Q)}
    (hb : MachineTileAlphabet.copy (default : Γ) ∈ ts) {qi qf : Q} (hq : idle qf ∈ ts)
    {k : ℕ} (h : Square ts qi qf k) (n : ℕ) : Square ts qi qf (k + n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact square_succ hb hq ih

theorem square_of_le {ts : List (Tile Γ Q)}
    (hb : MachineTileAlphabet.copy (default : Γ) ∈ ts) {qi qf : Q} (hq : idle qf ∈ ts)
    {k n : ℕ} (h : Square ts qi qf k) (hn : k ≤ n) : Square ts qi qf n := by
  simpa only [Nat.add_sub_of_le hn] using square_add hb hq h (n - k)

/-- The arithmetic size of a computation interior, excluding the outer board
borders. No claim about existence or forcing of scaffold tiles is made here. -/
def boardSize (n : ℕ) : ℕ := 2 ^ n - 2

theorem boardSize_large (k : ℕ) : k ≤ boardSize (k + 2) := by
  have hp : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => simp only [pow_succ]; omega
  have hh := hp (k + 2)
  unfold boardSize
  omega

theorem square_boardSize {ts : List (Tile Γ Q)}
    (hb : MachineTileAlphabet.copy (default : Γ) ∈ ts) {qi qf : Q} (hq : idle qf ∈ ts)
    {k : ℕ} (h : Square ts qi qf k) : ∃ n, Square ts qi qf (boardSize n) :=
  ⟨k + 2, square_of_le hb hq h (boardSize_large k)⟩

namespace Normalized

open TapeCleanup QuiescentNormalization

variable {Γ' Q' : Type}

theorem boardSize_iff_accepts (symbols : List (Cell Γ')) (hall : ∀ a, a ∈ symbols)
    {rows : List (NormalizedTables.Row Γ' Q')} (hf : Functional rows)
    (hq : (State.clean Phase.done, default, (State.clean Phase.done, default, none)) ∈ rows) :
    (∃ n, Square (palette symbols rows) .init (.clean .done) (boardSize n)) ↔
      NormalizedTables.Accepts rows := by
  constructor
  · rintro ⟨n, h⟩
    exact square_accepts symbols hall hf h
  · intro h
    obtain ⟨k, hk⟩ := accepts_square symbols hall hf h
    have hb : MachineTileAlphabet.copy (default : Cell Γ') ∈ palette symbols rows :=
      rule_mem_palette symbols (.copy _) (hall _) (none_supported rows) (none_supported rows)
    have hi : idle (State.clean Phase.done) ∈ palette symbols rows :=
      rule_mem_palette symbols (.stay hq) (hall _) (none_supported rows) (none_supported rows)
    exact square_boardSize hb hi hk

namespace Universal

theorem final_row (c : Nat.Partrec.Code) :
    (.clean .done, default, (.clean .done, default, none)) ∈ NormalizedTables.Universal.codeToTable c :=
  NormalizationComputability.final_row _ _ _ _

theorem boardSize_code_correct (c : Nat.Partrec.Code) :
    (c.eval 0).Dom ↔ ∃ n, Square
      (palette MachineTileFinitePatches.Normalized.Universal.symbols
        (NormalizedTables.Universal.codeToTable c)) .init (.clean .done) (boardSize n) :=
  (NormalizedTables.Universal.code_correct c).trans
    (boardSize_iff_accepts _ MachineTileFinitePatches.Normalized.Universal.mem_symbols
      (MachineTileRows.Normalized.Universal.code_functional c) (final_row c)).symm

end Universal
end Normalized
end PeriodicDomino.Internal.HaltingToTiling.MachineTileSquares
