module

/-
# Finite action-torus witnesses

The infinite-plane action interface is exactly equivalent to a finite table
with wraparound constraints at every entry, including both seams.
-/
public import PeriodicDomino.Internal.ActionTiling

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal

/-- Canonical finite index of an arbitrary integer coordinate. -/
def torusIndex (n : ℕ) (hn : 0 < n) (x : ℤ) : Fin n :=
  ⟨(x % (n : ℤ)).toNat, by
    have h₀ := Int.emod_nonneg x (by omega : (n : ℤ) ≠ 0)
    have h₁ := Int.emod_lt_of_pos x (by omega : 0 < (n : ℤ))
    omega⟩

@[simp] theorem torusIndex_cast (n : ℕ) (hn : 0 < n) (x : ℤ) :
    ((torusIndex n hn x).val : ℤ) = x % n := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

@[simp] theorem torusIndex_add (n : ℕ) (hn : 0 < n) (x : ℤ) :
    torusIndex n hn (x+n) = torusIndex n hn x := by
  apply Fin.ext
  simp [torusIndex]

@[simp] theorem torusIndex_fin (n : ℕ) (hn : 0 < n) (i : Fin n) :
    torusIndex n hn i.val = i := by
  apply Fin.ext
  simp only [torusIndex]
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.isLt)]
  simp

/-- Cyclic predecessor; at zero this wraps to the last entry. -/
def torusPred {n : ℕ} (i : Fin n) : Fin n :=
  torusIndex n (by have := i.isLt; omega) ((i.val : ℤ)-1)

@[simp] theorem torusPred_index (n : ℕ) (hn : 0 < n) (x : ℤ) :
    torusPred (torusIndex n hn x) = torusIndex n hn (x-1) := by
  unfold torusPred
  rw [torusIndex_cast]
  apply Fin.ext
  change (((x % n - 1) % n).toNat) = ((x-1) % n).toNat
  congr 1
  simp only [Int.sub_emod, Int.emod_emod]

/-- A genuinely finite witness. Each entry is an output color. The rule at
(i,j) takes the outputs of its cyclic west and north neighbors as parents.
All entries must be stored actions; no idle branch is allowed. -/
structure ActionTorus (ξ : Xi) where
  width : ℕ
  height : ℕ
  width_pos : 0 < width
  height_pos : 0 < height
  cell : Fin width → Fin height → Genome
  action : ∀ i j, (cell (torusPred i) j, cell i (torusPred j), cell i j) ∈ ξ

/-- Periodically extend a finite action torus to the entire plane. -/
def ActionTorus.toTiling {ξ : Xi} (a : ActionTorus ξ) : PeriodicActionTiling ξ where
  width := a.width
  height := a.height
  width_pos := a.width_pos
  height_pos := a.height_pos
  color x y := a.cell (torusIndex a.width a.width_pos x) (torusIndex a.height a.height_pos y)
  periodic_x x y := by rw [torusIndex_add]
  periodic_y x y := by rw [torusIndex_add]
  action x y := by
    simpa only [torusPred_index] using
      a.action (torusIndex a.width a.width_pos x) (torusIndex a.height a.height_pos y)

/-- Restrict a periodic plane to its finite fundamental rectangle. -/
def PeriodicActionTiling.toTorus {ξ : Xi} (a : PeriodicActionTiling ξ) : ActionTorus ξ where
  width := a.width
  height := a.height
  width_pos := a.width_pos
  height_pos := a.height_pos
  cell i j := a.color i.val j.val
  action i j := by
    have hx := periodic_int_mod (fun x => a.color x j.val) (a.width : ℤ)
      (fun x => a.periodic_x x j.val) ((i.val : ℤ)-1)
    have hy := periodic_int_mod (a.color i.val) (a.height : ℤ)
      (a.periodic_y i.val) ((j.val : ℤ)-1)
    simpa only [torusPred, torusIndex_cast, hx, hy] using a.action i.val j.val

/-- Sampling then extending recovers every integer-plane output exactly. -/
theorem PeriodicActionTiling.toTorus_toTiling_color {ξ : Xi} (a : PeriodicActionTiling ξ)
    (x y : ℤ) : a.toTorus.toTiling.color x y = a.color x y := by
  change a.color ((torusIndex a.width a.width_pos x).val : ℤ)
    ((torusIndex a.height a.height_pos y).val : ℤ) = a.color x y
  simpa only [torusIndex_cast] using a.color_mod x y

/-- Extending then sampling recovers every finite-table entry exactly. -/
theorem ActionTorus.toTiling_toTorus_cell {ξ : Xi} (a : ActionTorus ξ)
    (i : Fin a.width) (j : Fin a.height) : a.toTiling.toTorus.cell i j = a.cell i j := by
  simp only [PeriodicActionTiling.toTorus, ActionTorus.toTiling, torusIndex_fin]

/-- Finite and integer-plane periodic action witnesses are interchangeable. -/
theorem actionTorus_iff_periodicActionTiling (ξ : Xi) :
    Nonempty (ActionTorus ξ) ↔ Nonempty (PeriodicActionTiling ξ) :=
  ⟨fun ⟨a⟩ => ⟨a.toTiling⟩, fun ⟨a⟩ => ⟨a.toTorus⟩⟩

end PeriodicDomino.Internal
