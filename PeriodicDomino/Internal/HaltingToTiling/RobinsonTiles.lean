module

/-
Finite transcription of Mazoyer–Rapaport RR-1997-34, Figures 4–6.
A₀ has two cross prototypes and six arm prototypes, each with four rotations.
Kari duplicates the crosses with H/H and V/V diagonal corner labels, giving
40 interior tiles A₁. Figure 6 adds five boundary tiles A₂.

The protruding corners are NOT decorative: exactly one protruding cross must
cover each vertex, i.e. each 2×2 neighborhood has exactly one bump tile.
No aperiodicity or unbounded-size board theorem is assumed or proved here.
-/
public import PeriodicDomino.Internal.HaltingToTiling.NeighborhoodEncoding
public import Mathlib.Data.Fintype.Prod

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles

/-- None = absent; false = arrow tail entering the tile; true = outward head. -/
abbrev Port := Option Bool
/-- Ports in clockwise order along an edge: negative offset, midpoint, positive offset. -/
abbrev Edge := Port × Port × Port

@[ext] structure Arrows where
  n : Edge
  e : Edge
  s : Edge
  w : Edge
  deriving DecidableEq

@[ext] structure Data where
  arrows : Arrows
  bump : Bool
  nw : Bool -- false V, true H
  se : Bool
  deriving DecidableEq

abbrev Tile := Fin 45

def vacant : Edge := (none, none, none)
def reversePort (p : Port) : Port := p.map (! ·)
def dual (e : Edge) : Edge := (reversePort e.2.2, reversePort e.2.1, reversePort e.1)
def turn (a : Arrows) : Arrows := ⟨a.w, a.n, a.e, a.s⟩
def rotate : ℕ → Arrows → Arrows
  | 0, a => a
  | n + 1, a => turn (rotate n a)

def cross : Arrows :=
  ⟨(none, some true, none), (some true, some true, none),
    (none, some true, some true), (none, some true, none)⟩

/-- Upward principal arrow. `h` enables the upper side arrows on both W/E;
`v = 1/2` enables the west/east parallel principal arrow. -/
def arm (h : Bool) (v : ℕ) : Arrows :=
  ⟨(if v = 1 then some true else none, some true, if v = 2 then some true else none),
    (if h then some false else none, some false, none),
    (if v = 2 then some false else none, some false, if v = 1 then some false else none),
    (none, some false, if h then some false else none)⟩

def boundary : ℕ → Data
  | 0 => ⟨⟨vacant, (none, some false, none), vacant, (none, some false, none)⟩, false, false, true⟩
  | 1 => ⟨⟨vacant, (none, some false, none), vacant, (none, some false, some false)⟩, false, false, true⟩
  | 2 => ⟨⟨vacant, vacant, vacant, vacant⟩, false, true, true⟩
  | 3 => ⟨⟨(none, some false, none), vacant, (none, some false, none), vacant⟩, false, true, false⟩
  | _ => ⟨⟨(some false, some false, none), vacant, (none, some false, none), vacant⟩, false, true, false⟩

/-- IDs 0–15 are rotated crosses, 16–39 rotated arms, 40–44 boundary tiles.
This fixed numbering also makes the transcription easy to compare with the PDF. -/
def data (t : Tile) : Data :=
  if t.val < 16 then
    ⟨rotate (t.val / 4) cross, t.val / 2 % 2 == 1, t.val % 2 == 1, t.val % 2 == 1⟩
  else if t.val < 40 then
    let i := t.val - 16
    ⟨rotate (i / 6) (arm (i / 3 % 2 == 1) (i % 3)), false, i / 6 % 2 == 1, i / 6 % 2 == 0⟩
  else boundary (t.val - 40)

def IsBoundary (t : Tile) : Prop := 40 ≤ t.val

/-- The bump bit is determined by the other three tiles at the shared vertex,
not by an extra incoming edge color invented for the construction. -/
def key (t : Tile) := ((data t).arrows.n, (data t).arrows.w, (data t).nw, (data t).bump)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem key_injective : Function.Injective key := by decide

def Matches (a b c d : Tile) : Prop :=
  (data d).arrows.n = dual (data b).arrows.s ∧
  (data d).arrows.w = dual (data c).arrows.e ∧
  (data d).nw = (data a).se ∧
  (data a).bump.toNat + (data b).bump.toNat + (data c).bump.toNat + (data d).bump.toNat = 1

instance (a b c d : Tile) : Decidable (Matches a b c d) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Exact predecessor uniqueness, including the geometric corner constraint. -/
theorem matches_unique (a b c d d' : Tile) (h : Matches a b c d) (h' : Matches a b c d') : d = d' := by
  have hb : (data d).bump = (data d').bump := by
    have hh := h.2.2.2
    have hh' := h'.2.2.2
    cases he : (data d).bump <;> cases he' : (data d').bump <;>
      simp only [he, he', Bool.toNat_false, Bool.toNat_true] at hh hh' <;> first | rfl | omega
  apply key_injective
  exact congrArg₂ Prod.mk (h.1.trans h'.1.symm)
    (congrArg₂ Prod.mk (h.2.1.trans h'.2.1.symm) (congrArg₂ Prod.mk (h.2.2.1.trans h'.2.2.1.symm) hb))

def Toroidal {n : ℕ} [NeZero n] (g : Fin n → Fin n → Tile) : Prop :=
  ∀ x y, Matches (g x y) (g (x + 1) y) (g x (y + 1)) (g (x + 1) (y + 1))

def board2 (x y : Fin 2) : Tile :=
  ([3, 41, 44, 42] : List Tile).getD (y.val * 2 + x.val) 0

def board4 (x y : Fin 4) : Tile :=
  ([3, 19, 6, 40,
    37, 1, 26, 41,
    15, 33, 11, 40,
    43, 44, 43, 42] : List Tile).getD (y.val * 4 + x.val) 0

def board8 (x y : Fin 8) : Tile :=
  ([3, 19, 6, 16, 2, 19, 6, 40,
    37, 1, 26, 19, 39, 4, 25, 40,
    15, 33, 11, 16, 15, 32, 10, 40,
    34, 37, 34, 1, 23, 26, 23, 41,
    3, 20, 6, 30, 3, 21, 6, 40,
    37, 13, 27, 33, 38, 9, 25, 40,
    15, 31, 11, 30, 15, 31, 11, 40,
    43, 43, 43, 44, 43, 43, 43, 42] : List Tile).getD (y.val * 8 + x.val) 0

set_option maxRecDepth 8192 in
theorem board2_toroidal : Toroidal board2 := by unfold Toroidal; decide
set_option maxRecDepth 8192 in
theorem board4_toroidal : Toroidal board4 := by unfold Toroidal; decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem board8_toroidal : Toroidal board8 := by unfold Toroidal; decide

/-- The witnesses use A₂ exactly on the eastern and southern borders. -/
theorem board2_boundary : ∀ x y, IsBoundary (board2 x y) ↔ x.val = 1 ∨ y.val = 1 := by
  unfold IsBoundary; decide
theorem board4_boundary : ∀ x y, IsBoundary (board4 x y) ↔ x.val = 3 ∨ y.val = 3 := by
  unfold IsBoundary; decide
set_option maxRecDepth 8192 in
theorem board8_boundary : ∀ x y, IsBoundary (board8 x y) ↔ x.val = 7 ∨ y.val = 7 := by
  unfold IsBoundary; decide

end PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles
