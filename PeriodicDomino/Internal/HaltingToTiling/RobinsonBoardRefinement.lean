module

/-
A context-sensitive doubling rule for the exact Robinson/Kari alphabet.
The coarse vertex's unique bump chooses the fine bumped cross's rotation;
neighbor bumps choose the auxiliary arrows of the two intervening arms.
All four fine matching equations retain the Kari diagonal labels. These are
finite local certificates, not a bounded-board extrapolation.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles.Refinement

/-- Retain the original arrows and labels, removing only a cross's bump. -/
def clip (t : Tile) : Tile :=
  if t.val < 16 then ⟨t.val - 2 * (t.val / 2 % 2), by omega⟩ else t

/-- Vertical transmission of a tile's north edge, without auxiliary side arrows. -/
def northStem (t : Tile) : Tile :=
  (![16,16,16,16,16,16,16,16,18,18,18,18,17,17,17,17,
    16,17,18,16,17,18,28,28,28,29,29,29,28,29,30,28,29,30,
    28,28,28,30,30,30,40,40,40,28,30] : Fin 45 → Tile) t

/-- Horizontal transmission of a tile's west edge, without auxiliary side arrows. -/
def westStem (t : Tile) : Tile :=
  (![34,34,34,34,36,36,36,36,35,35,35,35,34,34,34,34,
    22,22,22,23,23,23,22,23,24,22,23,24,22,22,22,24,24,24,
    34,35,36,34,35,36,22,23,43,43,43] : Fin 45 → Tile) t

def sideArrows (t : Tile) (h : Bool) : Tile := if h && t.val < 40 then t + 3 else t

def northChild (b d : Tile) : Tile :=
  sideArrows (northStem d) ((data b).bump || (data d).bump)

def westChild (c d : Tile) : Tile :=
  sideArrows (westStem d) ((data c).bump || (data d).bump)

/-- The bump is at d/c/a/b when the new cross points SE/SW/NW/NE respectively. -/
def cornerChild (a _b c d : Tile) : Tile :=
  let r : Fin 4 := if (data d).bump then 0 else if (data c).bump then 1
    else if (data a).bump then 2 else 3
  ⟨4 * r.val + 2 + (data d).nw.toNat, by have := r.isLt; have := Bool.toNat_le (data d).nw; omega⟩

theorem clip_data : ∀ t : Tile, data (clip t) = {data t with bump := false} := by decide

theorem northChild_ports : ∀ b d : Tile,
    (data (northChild b d)).arrows.n = (data d).arrows.n ∧
    (data (northChild b d)).arrows.s = dual (data d).arrows.n ∧
    (data (northChild b d)).nw = false ∧ (data (northChild b d)).se = true ∧
    (data (northChild b d)).bump = false := by decide

theorem westChild_ports : ∀ c d : Tile,
    (data (westChild c d)).arrows.w = (data d).arrows.w ∧
    (data (westChild c d)).arrows.e = dual (data d).arrows.w ∧
    (data (westChild c d)).nw = true ∧ (data (westChild c d)).se = false ∧
    (data (westChild c d)).bump = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
set_option synthInstance.maxSize 512 in
/-- All four refined vertices around one coarse vertex. Order the finite
hypotheses so kernel evaluation prunes incompatible edges before branching. -/
theorem local_matches : ∀ a b : Tile,
    (data b).arrows.w = dual (data a).arrows.e →
    ∀ c : Tile, (data c).arrows.n = dual (data a).arrows.s →
    ∀ d : Tile, (data d).arrows.w = dual (data c).arrows.e →
    (data d).arrows.n = dual (data b).arrows.s →
    (data a).se = (data d).nw →
    (data a).bump.toNat + (data b).bump.toNat + (data c).bump.toNat + (data d).bump.toNat = 1 →
    Matches (clip a) (westChild a b) (northChild a c) (cornerChild a b c d) ∧
    Matches (westChild a b) (clip b) (cornerChild a b c d) (northChild b d) ∧
    Matches (northChild a c) (cornerChild a b c d) (clip c) (westChild c d) ∧
    Matches (cornerChild a b c d) (northChild b d) (westChild c d) (clip d) := by decide

/-- The two boundary flags distinguish east, south and their common corner. -/
def East (t : Tile) : Prop := t = 40 ∨ t = 41 ∨ t = 42
def South (t : Tile) : Prop := t = 42 ∨ t = 43 ∨ t = 44
instance (t : Tile) : Decidable (East t) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))
instance (t : Tile) : Decidable (South t) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

theorem boundary_iff : ∀ t : Tile, IsBoundary t ↔ East t ∨ South t := by
  unfold IsBoundary; decide

theorem clip_boundary : ∀ t : Tile,
    (East (clip t) ↔ East t) ∧ (South (clip t) ↔ South t) := by decide

theorem northChild_boundary : ∀ b d : Tile,
    (East (northChild b d) ↔ East d) ∧ ¬ South (northChild b d) := by decide

theorem westChild_boundary : ∀ c d : Tile,
    ¬ East (westChild c d) ∧ (South (westChild c d) ↔ South d) := by decide

theorem cornerChild_interior (a b c d : Tile) : (cornerChild a b c d).val < 16 := by
  unfold cornerChild
  dsimp only
  have h (r : Fin 4) : 4 * r.val + 2 + (data d).nw.toNat < 16 := by
    have := r.isLt
    have := Bool.toNat_le (data d).nw
    omega
  exact h _

end PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles.Refinement
