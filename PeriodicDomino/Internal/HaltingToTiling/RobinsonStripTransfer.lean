module

/-
Scale-parametric transfer along recursively specified Robinson boundary words.
These words record all three ports through the actual Horizontal/Vertical
predicates. Their occurrence on arbitrary-rank geometric supercrosses remains
a separate obligation; no hierarchy or global alignment is assumed here.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonCorridors

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles
namespace StripTransfer

/-- A nonempty interior strip, specified by its first and last tiles. `across`
matches it to the boundary word; `along` matches consecutive strip tiles. -/
def Transfer (across along : Tile → Tile → Prop) : List Tile → Tile → Tile → Prop
  | [], _, _ => False
  | [b], a, z => a.val < 40 ∧ across b a ∧ a = z
  | b :: c :: bs, a, z => a.val < 40 ∧ across b a ∧
      ∃ t : Tile, along a t ∧ Transfer across along (c :: bs) t z

instance transferDecidable (across along : Tile → Tile → Prop)
    [DecidableRel across] [DecidableRel along] :
    ∀ (w : List Tile) (a z : Tile), Decidable (Transfer across along w a z)
  | [], _, _ => inferInstanceAs (Decidable False)
  | [_], _, _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | _ :: c :: cs, _, z => by
      letI : ∀ t, Decidable (Transfer across along (c :: cs) t z) :=
        fun t => transferDecidable across along (c :: cs) t z
      exact inferInstanceAs (Decidable (_ ∧ _ ∧ ∃ _, _ ∧ _))

/-- Concatenating nonempty boundaries joins their strips by one actual edge. -/
theorem transfer_append (across along : Tile → Tile → Prop)
    (u v : List Tile) (hu : u ≠ []) (hv : v ≠ []) (a z : Tile) :
    Transfer across along (u ++ v) a z ↔
      ∃ b c : Tile, Transfer across along u a b ∧ along b c ∧
        Transfer across along v c z := by
  induction u generalizing a with
  | nil => exact False.elim (hu rfl)
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases v with
      | nil => exact False.elim (hv rfl)
      | cons c cs => simp [Transfer, and_assoc]
    | cons c cs =>
      have ih' (t : Tile) : Transfer across along (c :: (cs ++ v)) t z ↔
          ∃ b d, Transfer across along (c :: cs) t b ∧ along b d ∧
            Transfer across along v d z := ih (by simp) t
      simp only [List.cons_append, Transfer]
      simp_rw [ih']
      aesop

/-- Replacing either nonempty boundary word by another with the same endpoint
relation preserves transfer across their concatenation. -/
theorem transfer_append_congr (across along : Tile → Tile → Prop)
    {u u' v v' : List Tile} (hu : u ≠ []) (hu' : u' ≠ [])
    (hv : v ≠ []) (hv' : v' ≠ [])
    (huu : ∀ a z, Transfer across along u a z ↔ Transfer across along u' a z)
    (hvv : ∀ a z, Transfer across along v a z ↔ Transfer across along v' a z)
    (a z : Tile) : Transfer across along (u ++ v) a z ↔
      Transfer across along (u' ++ v') a z := by
  rw [transfer_append across along u v hu hv, transfer_append across along u' v' hu' hv']
  simp only [huu, hvv]

/-- East boundary, top to bottom. Only edge signatures matter: the clipped
cross with axis zero is a canonical representative, not a bump hypothesis. -/
def eastWord : ℕ → Fin 4 → List Tile
  | 0, r => [clippedCross r 0]
  | k + 1, r => eastWord k 1 ++ [macroEast r] ++ eastWord k 2

theorem eastWord_ne_nil (k : ℕ) (r : Fin 4) : eastWord k r ≠ [] := by
  cases k <;> simp [eastWord]

theorem eastWord_length (k : ℕ) (r : Fin 4) : (eastWord k r).length + 1 = 2 ^ (k + 1) := by
  induction k generalizing r with
  | zero => simp [eastWord]
  | succ k ih =>
    simp only [eastWord, List.length_append, List.length_singleton]
    have h1 := ih 1
    have h2 := ih 2
    rw [pow_succ]
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
/-- The finite relation fixed point used by the all-rank induction below.
This checks endpoint relations, not just their cardinalities or terminal sets. -/
theorem east_fixed : ∀ (r : Fin 4) (a z : Tile),
    Transfer Horizontal Vertical (eastWord 2 r) a z ↔
      Transfer Horizontal Vertical (eastWord 1 r) a z := by decide

/-- Every positive rank has exactly the same east-strip endpoint relation.
The finite fixed point is lifted by concatenation, not by bounded rank checking. -/
theorem east_stable (k : ℕ) (r : Fin 4) (a z : Tile) :
    Transfer Horizontal Vertical (eastWord (k + 1) r) a z ↔
      Transfer Horizontal Vertical (eastWord 1 r) a z := by
  induction k generalizing r a z with
  | zero => rfl
  | succ k ih =>
    have hleft (s : Fin 4) (a z : Tile) :
        Transfer Horizontal Vertical (eastWord (k + 1) 1 ++ [macroEast s]) a z ↔
        Transfer Horizontal Vertical (eastWord 1 1 ++ [macroEast s]) a z :=
      transfer_append_congr Horizontal Vertical
        (eastWord_ne_nil _ _) (eastWord_ne_nil _ _) (by simp) (by simp)
        (ih 1) (fun _ _ => Iff.rfl) a z
    have h := transfer_append_congr Horizontal Vertical
      (u := eastWord (k + 1) 1 ++ [macroEast r])
      (u' := eastWord 1 1 ++ [macroEast r])
      (by simp) (by simp) (eastWord_ne_nil _ _) (eastWord_ne_nil _ _)
      (hleft r) (ih 2) a z
    exact h.trans (east_fixed r a z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem east_one_tail : ∀ a z : Tile,
    Transfer Horizontal Vertical (eastWord 1 0) a z → z = 16 ∨ z = 17 ∨ z = 18 := by decide

/-- The short east-strip tail conclusion holds at every positive rank for
an actual strip matched to the recursive boundary word. -/
theorem east_tail (k : ℕ) {a z : Tile}
    (h : Transfer Horizontal Vertical (eastWord (k + 1) 0) a z) :
    z = 16 ∨ z = 17 ∨ z = 18 :=
  east_one_tail a z ((east_stable k 0 a z).mp h)

/-- South boundary, left to right. The two recursive halves have southwest
and southeast root rotations respectively. -/
def southWord : ℕ → Fin 4 → List Tile
  | 0, r => [clippedCross r 0]
  | k + 1, r => southWord k 3 ++ [macroSouth r] ++ southWord k 2

theorem southWord_ne_nil (k : ℕ) (r : Fin 4) : southWord k r ≠ [] := by
  cases k <;> simp [southWord]

theorem southWord_length (k : ℕ) (r : Fin 4) : (southWord k r).length + 1 = 2 ^ (k + 1) := by
  induction k generalizing r with
  | zero => simp [southWord]
  | succ k ih =>
    simp only [southWord, List.length_append, List.length_singleton]
    have h1 := ih 3
    have h2 := ih 2
    rw [pow_succ]
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
/-- The analogous finite fixed point for horizontal strips below a boundary. -/
theorem south_fixed : ∀ (r : Fin 4) (a z : Tile),
    Transfer Vertical Horizontal (southWord 2 r) a z ↔
      Transfer Vertical Horizontal (southWord 1 r) a z := by decide

/-- All positive ranks have the same south-strip endpoint relation. -/
theorem south_stable (k : ℕ) (r : Fin 4) (a z : Tile) :
    Transfer Vertical Horizontal (southWord (k + 1) r) a z ↔
      Transfer Vertical Horizontal (southWord 1 r) a z := by
  induction k generalizing r a z with
  | zero => rfl
  | succ k ih =>
    have hleft (s : Fin 4) (a z : Tile) :
        Transfer Vertical Horizontal (southWord (k + 1) 3 ++ [macroSouth s]) a z ↔
        Transfer Vertical Horizontal (southWord 1 3 ++ [macroSouth s]) a z :=
      transfer_append_congr Vertical Horizontal
        (southWord_ne_nil _ _) (southWord_ne_nil _ _) (by simp) (by simp)
        (ih 3) (fun _ _ => Iff.rfl) a z
    have h := transfer_append_congr Vertical Horizontal
      (u := southWord (k + 1) 3 ++ [macroSouth r])
      (u' := southWord 1 3 ++ [macroSouth r])
      (by simp) (by simp) (southWord_ne_nil _ _) (southWord_ne_nil _ _)
      (hleft r) (ih 2) a z
    exact h.trans (south_fixed r a z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem south_one_tail : ∀ a z : Tile,
    Transfer Vertical Horizontal (southWord 1 0) a z → z = 34 ∨ z = 35 ∨ z = 36 := by decide

theorem south_tail (k : ℕ) {a z : Tile}
    (h : Transfer Vertical Horizontal (southWord (k + 1) 0) a z) :
    z = 34 ∨ z = 35 ∨ z = 36 :=
  south_one_tail a z ((south_stable k 0 a z).mp h)

end StripTransfer
end PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles
