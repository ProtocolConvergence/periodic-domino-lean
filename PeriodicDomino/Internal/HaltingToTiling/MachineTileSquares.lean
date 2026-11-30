module

/-
Finite square computation boards defined by actual finite palette strips and
explicit boundary labels. No machine-run certificate is part of the board.
This module does not force such a board in a periodic tiling.
-/
public import PeriodicDomino.Internal.HaltingToTiling.MachineTileGeometry
public import PeriodicDomino.Internal.HaltingToTiling.MachineTileFinitePatches

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.MachineTileSquares

open Turing MachineTiles MachineTileRows MachineTileFinitePatches

variable {Γ Q : Type} [Inhabited Γ]

/-- A square row has one more corner than north edge. Its eastern input
corner is blank, the next western corner is blank, and W/E signals are empty.
The bottom-right accepting corner is produced by the last row, not consumed. -/
def Row (ts : List (Tile Γ Q)) (f g : Frontier Γ Q) : Prop :=
  ∃ input out south, f.corners = input ++ [(default, none)] ∧
    PaletteStrip ts input f.north none out south none ∧
    g.corners = (default, none) :: out ∧ g.north = south ∧ g.row = f.row + 1

def top (k : ℕ) (q : Q) : Frontier Γ Q :=
  ⟨0, (default, some q) :: List.replicate k (default, none), List.replicate k none⟩

def bottom (k : ℕ) (q : Q) : Frontier Γ Q :=
  ⟨k, List.replicate k (default, none) ++ [(default, some q)], List.replicate k none⟩

/-- A genuine fixed-width square: `k` north inputs, `k` geometric rows,
initialized NW corner and accepting SE corner, all other boundaries blank. -/
def Square (ts : List (Tile Γ Q)) (initial final : Q) (k : ℕ) : Prop :=
  0 < k ∧ Relation.ReflTransGen (Row ts) (top k initial) (bottom k final)

omit [Inhabited Γ] in
theorem paletteStrip_lengths {ts : List (Tile Γ Q)}
    {cs ds : List (Corner Γ Q)} {ns ss : List (Option Q)} {w z : Option Q}
    (h : PaletteStrip ts cs ns w ds ss z) :
    ns.length = cs.length ∧ ds.length = cs.length ∧ ss.length = cs.length := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ _ ih => simpa only [List.length_cons, Nat.succ.injEq] using ih

theorem row_geometry {ts : List (Tile Γ Q)} {f g : Frontier Γ Q} (h : Row ts f g) :
    g.row = f.row + 1 ∧ g.corners.length = f.corners.length ∧
      g.north.length = f.north.length ∧ f.corners.length = f.north.length + 1 := by
  obtain ⟨input, out, ss, hi, hs, ho, hn, hy⟩ := h
  obtain ⟨hni, hoi, hsi⟩ := paletteStrip_lengths hs
  simp only [hi, ho, hn, List.length_append, List.length_cons, List.length_nil]
  exact ⟨hy, by omega, by omega, by omega⟩

omit [Inhabited Γ] in
theorem paletteStrip_append {ts : List (Tile Γ Q)}
    {cs ds cs' ds' : List (Corner Γ Q)} {ns ss ns' ss' : List (Option Q)}
    {w mid z : Option Q}
    (h : PaletteStrip ts cs ns w ds ss mid) (h' : PaletteStrip ts cs' ns' mid ds' ss' z) :
    PaletteStrip ts (cs ++ cs') (ns ++ ns') w (ds ++ ds') (ss ++ ss') z := by
  induction h with
  | nil => exact h'
  | cons ht _ ih => exact .cons ht (ih h')

theorem blank_strip {ts : List (Tile Γ Q)}
    (hb : MachineTileAlphabet.copy (default : Γ) ∈ ts) (n : ℕ) :
    PaletteStrip ts (List.replicate n (default, none)) (List.replicate n none) none
      (List.replicate n (default, none)) (List.replicate n none) none := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact .cons hb ih

/-- Fill the part of the staircase east of the square with blank copy tiles.
This is a concrete extension of arbitrary square rows, not an extraction of
an assumed source computation. -/
def inflate (f : Frontier Γ Q) : Frontier Γ Q :=
  ⟨f.row, f.corners ++ List.replicate f.row (default, none),
    f.north ++ List.replicate (f.row + 1) none⟩

theorem inflate_row {ts : List (Tile Γ Q)}
    (hb : MachineTileAlphabet.copy (default : Γ) ∈ ts)
    {f g : Frontier Γ Q} (h : Row ts f g) : RowStepUsing ts (inflate f) (inflate g) := by
  obtain ⟨input, out, ss, hi, hs, ho, hn, hy⟩ := h
  refine ⟨out ++ List.replicate (f.row + 1) (default, none),
    ss ++ List.replicate (f.row + 1) none, ?_, ?_, ?_, hy⟩
  · have hp := paletteStrip_append hs (blank_strip hb (f.row + 1))
    simpa only [inflate, hi, List.append_assoc, List.singleton_append, List.replicate_succ] using hp
  · simp only [inflate, ho, hy, List.cons_append]
  · simp only [inflate, hn, hy, List.append_assoc]
    congr 1
    rw [← List.replicate_one, ← List.replicate_add]

theorem inflate_reaches {ts : List (Tile Γ Q)}
    (hb : MachineTileAlphabet.copy (default : Γ) ∈ ts)
    {f g : Frontier Γ Q} (h : Relation.ReflTransGen (Row ts) f g) :
    Relation.ReflTransGen (RowStepUsing ts) (inflate f) (inflate g) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (inflate_row hb hs)

def endpoint (k : ℕ) (q : Q) : Config Γ Q :=
  ⟨k, List.replicate k default, default, List.replicate k default, q, .corner⟩

theorem inflate_bottom (k : ℕ) (q : Q) : inflate (bottom k q : Frontier Γ Q) = encode (endpoint k q) := by
  apply Frontier.ext
  · rfl
  · simp [inflate, bottom, encode, endpoint, corners, plain, List.append_assoc]
  · simp [inflate, bottom, encode, endpoint, north, quiet, List.append_assoc, List.replicate_succ]

theorem endpoint_interpret (k : ℕ) (q : Q) :
    interpret (endpoint k q : Config Γ Q) = (0, ⟨q, Tape.mk₁ []⟩) := by
  have ht : (interpret (endpoint k q : Config Γ Q)).2.Tape = Tape.mk₁ [] :=
    (tape_blank_iff _).mpr (by simp [endpoint])
  apply Prod.ext
  · simp [interpret, endpoint]
  · exact congrArg (TM0.Cfg.mk q) ht

namespace Normalized

open TapeCleanup QuiescentNormalization

variable {Γ' Q' : Type}

theorem inflate_top (k : ℕ) :
    inflate (top k (.init : State Q') : Frontier (Cell Γ') (State Q')) =
      encode (pad k MachineTileRows.Normalized.start) := by
  apply Frontier.ext
  · rfl
  · simp [inflate, top, encode, pad, MachineTileRows.Normalized.start, corners, plain]
  · simp [inflate, top, encode, pad, MachineTileRows.Normalized.start, north, quiet]
    rw [← List.replicate_one, ← List.replicate_add, List.replicate_succ]

/-- Soundness of an arbitrary finite square with explicit borders. The proof
extends it with copy tiles and invokes the independently proved raw decoder. -/
theorem square_accepts (symbols : List (Cell Γ')) (hall : ∀ a, a ∈ symbols)
    {rows : List (NormalizedTables.Row Γ' Q')} (hf : Functional rows) {k : ℕ}
    (h : Square (palette symbols rows) .init (.clean .done) k) : NormalizedTables.Accepts rows := by
  have hb : MachineTileAlphabet.copy (default : Cell Γ') ∈ palette symbols rows :=
    rule_mem_palette symbols (.copy _) (hall _) (none_supported rows) (none_supported rows)
  have hr := inflate_reaches hb h.2
  rw [inflate_top, inflate_bottom] at hr
  apply (MachineTileFinitePatches.Normalized.acceptingPatch_iff symbols hall hf).mp
  exact ⟨k, endpoint k (.clean .done), rfl, endpoint_interpret k _, hr⟩

end Normalized
end PeriodicDomino.Internal.HaltingToTiling.MachineTileSquares
