module

public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce

@[expose] public section

namespace PeriodicDomino.Wang

/-- A Wang tile with four edge colors. -/
structure Tile where
  W : ℕ
  N : ℕ
  S : ℕ
  E : ℕ
  deriving DecidableEq

/-- The source tile's four edge colors, in W/N/S/E order. -/
def Tile.codeEquiv : Tile ≃ ℕ × ℕ × ℕ × ℕ where
  toFun t := (t.W, t.N, t.S, t.E)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Denumerable Tile := Denumerable.ofEquiv _ Tile.codeEquiv

/-- A tiling uses tiles from `s` and matches colors across every shared edge. -/
def IsTiling (s : Finset Tile) (f : ℤ → ℤ → Tile) : Prop :=
  (∀ row col, (f row col).S = (f (row + 1) col).N) ∧
  (∀ row col, (f row col).E = (f row (col + 1)).W) ∧
  ∀ row col, f row col ∈ s

/-- A rectangular block can be repeated across the plane, matching at both seams. -/
def HasPeriodicTiling (s : Finset Tile) : Prop :=
  ∃ (f : ℤ → ℤ → Tile) (height width : ℕ), IsTiling s f ∧ 0 < height ∧ 0 < width ∧
    (∀ row col, f (row + height) col = f row col) ∧
    (∀ row col, f row (col + width) = f row col)

/-- An allowed unordered pair of west and north colors. -/
def Compatible (s : Finset Tile) (a b : ℕ) : Prop :=
  ∃ t ∈ s, (t.W = a ∧ t.N = b) ∨ (t.W = b ∧ t.N = a)

def NWDeterministic (s : Finset Tile) : Prop :=
  ∀ t ∈ s, ∀ u ∈ s, t.N = u.N → t.W = u.W → t = u

def NWCommutative (s : Finset Tile) : Prop :=
  ∀ t ∈ s, Tile.mk t.N t.W t.S t.E ∈ s

def SEIdentical (s : Finset Tile) : Prop := ∀ t ∈ s, t.S = t.E

/-- With E=S as output, replacing either input by that output disables the pair. -/
def ParentIncompatible (s : Finset Tile) : Prop :=
  ∀ t ∈ s, ¬ Compatible s t.W t.E ∧ ¬ Compatible s t.N t.E

/-- After two linked tiles, neither original input may pair with the final output. -/
def GrandparentIncompatible (s : Finset Tile) : Prop :=
  ∀ t ∈ s, ∀ u ∈ s, (t.E = u.W ∨ t.E = u.N) → ¬ Compatible s t.W u.E ∧ ¬ Compatible s t.N u.E

theorem undecidable : ¬ ComputablePred HasPeriodicTiling := by
  sorry

/-- No total computable test agrees with periodic tilability on all promised inputs. -/
abbrev UndecidableOn (promise : Finset Tile → Prop) : Prop :=
  ¬ ∃ P : Finset Tile → Prop, ComputablePred P ∧
    ∀ s, promise s → (P s ↔ HasPeriodicTiling s)

theorem restricted_undecidable :
    UndecidableOn (fun s =>
      NWDeterministic s ∧ NWCommutative s ∧ SEIdentical s ∧
      ParentIncompatible s ∧ GrandparentIncompatible s) := by
  sorry

theorem nw_deterministic_undecidable : UndecidableOn NWDeterministic := by
  sorry

theorem nw_commutative_undecidable : UndecidableOn NWCommutative := by
  sorry

theorem se_identical_undecidable : UndecidableOn SEIdentical := by
  sorry

theorem parent_incompatible_undecidable : UndecidableOn ParentIncompatible := by
  sorry

theorem grandparent_incompatible_undecidable : UndecidableOn GrandparentIncompatible := by
  sorry

end PeriodicDomino.Wang
