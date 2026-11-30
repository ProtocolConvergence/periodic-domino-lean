module

/-
The ten B-layer tiles of Mazoyer–Rapaport RR-1997-34 Figure 9. Diagonal
arrows and cardinal border arrows are distinct matching data. This is the
actual finite border alphabet, not an assumed board-forcing interface.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.BoardBorderTiles

-- The enum Fintype derivation rewrites through List-to-Multiset coercions.
set_option backward.isDefEq.respectTransparency false in
inductive Mark | blank | c | tail | head deriving DecidableEq, Fintype

set_option backward.isDefEq.respectTransparency false in
inductive Tile | down | up | nw | north | west | ne | east | se | south | sw
  deriving DecidableEq, Fintype

structure Data where
  n : Mark
  e : Mark
  s : Mark
  w : Mark
  nw : Option Bool
  se : Option Bool
  deriving DecidableEq

def dual : Mark → Mark
  | .tail => .head
  | .head => .tail
  | .blank => .blank
  | .c => .c

def data : Tile → Data
  | .down => ⟨.blank, .blank, .blank, .blank, some false, some true⟩
  | .up => ⟨.blank, .blank, .blank, .blank, some true, some false⟩
  | .nw => ⟨.c, .head, .tail, .c, none, some true⟩
  | .north => ⟨.blank, .head, .blank, .tail, none, some true⟩
  | .west => ⟨.head, .blank, .tail, .blank, none, some false⟩
  | .ne => ⟨.c, .c, .head, .tail, none, none⟩
  | .east => ⟨.tail, .blank, .head, .blank, some false, none⟩
  | .se => ⟨.tail, .c, .c, .head, some false, none⟩
  | .south => ⟨.blank, .tail, .blank, .head, some true, none⟩
  | .sw => ⟨.head, .tail, .c, .c, none, none⟩

def Horizontal (a b : Tile) : Prop := (data b).w = dual (data a).e
def Vertical (a b : Tile) : Prop := (data b).n = dual (data a).s
def Diagonal (a b : Tile) : Prop := (data b).nw = RobinsonTiles.reversePort (data a).se

def Matches (a b c d : Tile) : Prop := Vertical b d ∧ Horizontal c d ∧ Diagonal a d

def Corner (t : Tile) : Prop := t = .nw ∨ t = .ne ∨ t = .se ∨ t = .sw
def HLine (t : Tile) : Prop := t = .north ∨ t = .south
def VLine (t : Tile) : Prop := t = .west ∨ t = .east
def Internal (t : Tile) : Prop := t = .down ∨ t = .up
def SEBorder (t : Tile) : Prop := t = .ne ∨ t = .east ∨ t = .se ∨ t = .south ∨ t = .sw

instance (a b : Tile) : Decidable (Horizontal a b) := inferInstanceAs (Decidable (_ = _))
instance (a b : Tile) : Decidable (Vertical a b) := inferInstanceAs (Decidable (_ = _))
instance (a b : Tile) : Decidable (Diagonal a b) := inferInstanceAs (Decidable (_ = _))
instance (t : Tile) : Decidable (Corner t) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))
instance (t : Tile) : Decidable (HLine t) := inferInstanceAs (Decidable (_ ∨ _))
instance (t : Tile) : Decidable (VLine t) := inferInstanceAs (Decidable (_ ∨ _))
instance (t : Tile) : Decidable (Internal t) := inferInstanceAs (Decidable (_ ∨ _))
instance (t : Tile) : Decidable (SEBorder t) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _ ∨ _))

def key (t : Tile) := ((data t).n, (data t).w, (data t).nw)
theorem key_injective : Function.Injective key := by decide

theorem matches_unique (a b c d d' : Tile) (h : Matches a b c d) (h' : Matches a b c d') : d = d' := by
  apply key_injective
  exact congrArg₂ Prod.mk (h.1.trans h'.1.symm)
    (congrArg₂ Prod.mk (h.2.1.trans h'.2.1.symm) (h.2.2.trans h'.2.2.symm))

/-- Exact finite local consequences used below, not geometric assumptions. -/
theorem hline_next : ∀ a b, HLine a → Horizontal a b → ¬ Corner b → HLine b := by decide
theorem vline_next : ∀ a b, VLine a → Vertical a b → ¬ Corner b → VLine b := by decide
theorem lines_disjoint : ∀ t, HLine t → VLine t → False := by decide

theorem down_next : ∀ a b, (a = .down ∨ a = .north) → Diagonal a b →
    ¬ VLine b → ¬ Corner b → b = .down := by decide

theorem up_prev : ∀ a b, (b = .up ∨ b = .south) → Diagonal a b →
    ¬ VLine a → ¬ Corner a → a = .up := by decide

theorem up_next : ∀ a b, (a = .up ∨ a = .west) → Diagonal a b →
    ¬ HLine b → ¬ Corner b → b = .up := by decide

theorem down_prev : ∀ a b, (b = .down ∨ b = .east) → Diagonal a b →
    ¬ HLine a → ¬ Corner a → a = .down := by decide

theorem west_predecessor : ∀ a b, (b = .west ∨ b = .sw) → Vertical a b → a ≠ .nw → a = .west := by decide
theorem south_predecessor : ∀ a b, (b = .south ∨ b = .se) → Horizontal a b → a ≠ .sw → a = .south := by decide
theorem east_successor : ∀ a b, (a = .east ∨ a = .ne) → Vertical a b → b ≠ .se → b = .east := by decide

def Toroidal {m n : ℕ} [NeZero m] [NeZero n] (g : Fin m → Fin n → Tile) : Prop :=
  ∀ x y, Horizontal (g x y) (g (x + 1) y) ∧ Vertical (g x y) (g x (y + 1)) ∧
    Diagonal (g x y) (g (x + 1) (y + 1))

/-- A square border and its two diagonal interior regions. The examples below
check small sizes; BoardBorderBoards proves validity at every side ≥ 2. -/
def board {n : ℕ} (x y : Fin n) : Tile :=
  if y.val = 0 then
    if x.val = 0 then .nw else if x.val + 1 = n then .ne else .north
  else if x.val = 0 then
    if y.val + 1 = n then .sw else .west
  else if x.val + 1 = n then
    if y.val + 1 = n then .se else .east
  else if y.val + 1 = n then .south
  else if y.val ≤ x.val then .down else .up

theorem board2_toroidal : Toroidal (board (n := 2)) := by unfold Toroidal; decide
theorem board4_toroidal : Toroidal (board (n := 4)) := by unfold Toroidal; decide
set_option maxRecDepth 8192 in
theorem board8_toroidal : Toroidal (board (n := 8)) := by unfold Toroidal; decide

def code : Tile → Fin 10
  | .down => 0 | .up => 1 | .nw => 2 | .north => 3 | .west => 4
  | .ne => 5 | .east => 6 | .se => 7 | .south => 8 | .sw => 9

theorem code_injective : Function.Injective code := by decide

theorem seBorder_not_internal : ∀ t, SEBorder t → ¬ Internal t := by decide

end PeriodicDomino.Internal.HaltingToTiling.BoardBorderTiles
