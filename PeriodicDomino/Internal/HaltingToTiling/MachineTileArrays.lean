module

/-
A local finite port array to the established raw Square interface. Membership
is checked independently at every tile; no run or frontier trace is supplied.
Corners move diagonally: tile (x,y) reads c(x,y) and writes c(x+1,y+1).
-/
public import PeriodicDomino.Internal.HaltingToTiling.MachineTileSquares
public import Mathlib.Data.List.OfFn

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.MachineTileArrays

open MachineTiles MachineTileFinitePatches MachineTileSquares MachineTileRows

variable {Γ Q : Type}

theorem paletteStrip_ofFn {ts : List (Tile Γ Q)} {k : ℕ}
    (c d : Fin k → Corner Γ Q) (n s : Fin k → Option Q) (e : Fin (k+1) → Option Q)
    (hm : ∀ x, (c x, n x, e x.castSucc, d x, e x.succ, s x) ∈ ts) :
    PaletteStrip ts (List.ofFn c) (List.ofFn n) (e 0)
      (List.ofFn d) (List.ofFn s) (e (Fin.last k)) := by
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    simp only [List.ofFn_succ]
    refine .cons (hm 0) ?_
    exact ih (fun x => c x.succ) (fun x => d x.succ)
      (fun x => n x.succ) (fun x => s x.succ) (fun x => e x.succ) (fun x => hm x.succ)

variable [Inhabited Γ]

/-- Ordinary pointwise port/boundary constraints for a k×k tile array. -/
structure Grid (ts : List (Tile Γ Q)) (initial final : Q) (k : ℕ) where
  corner : Fin (k+1) → Fin (k+1) → Corner Γ Q
  north : Fin k → Fin (k+1) → Option Q
  east : Fin (k+1) → Fin k → Option Q
  member : ∀ x y, (corner x.castSucc y.castSucc, north x y.castSucc, east x.castSucc y,
    corner x.succ y.succ, east x.succ y, north x y.succ) ∈ ts
  west_empty : ∀ y, east 0 y = none
  east_empty : ∀ y, east (Fin.last k) y = none
  west_blank : ∀ y : Fin k, corner 0 y.succ = (default, none)
  east_blank : ∀ y : Fin k, corner (Fin.last k) y.castSucc = (default, none)
  top_corner : ∀ x, corner x 0 = if x.val = 0 then (default, some initial) else (default, none)
  bottom_corner : ∀ x, corner x (Fin.last k) =
    if x.val = k then (default, some final) else (default, none)
  top_empty : ∀ x, north x 0 = none
  bottom_empty : ∀ x, north x (Fin.last k) = none

namespace Grid

variable {ts : List (Tile Γ Q)} {initial final : Q} {k : ℕ}

def frontier (g : Grid ts initial final k) (y : Fin (k+1)) : Frontier Γ Q :=
  ⟨y.val, List.ofFn (fun x => g.corner x y), List.ofFn (fun x => g.north x y)⟩

theorem row (g : Grid ts initial final k) (y : Fin k) :
    Row ts (g.frontier y.castSucc) (g.frontier y.succ) := by
  refine ⟨List.ofFn (fun x : Fin k => g.corner x.castSucc y.castSucc),
    List.ofFn (fun x : Fin k => g.corner x.succ y.succ),
    List.ofFn (fun x => g.north x y.succ), ?_, ?_, ?_, rfl, rfl⟩
  · dsimp [frontier]
    rw [List.ofFn_succ', List.concat_eq_append, g.east_blank]
  · simpa only [frontier, g.west_empty, g.east_empty] using
      paletteStrip_ofFn (fun x => g.corner x.castSucc y.castSucc)
        (fun x => g.corner x.succ y.succ) (fun x => g.north x y.castSucc)
        (fun x => g.north x y.succ) (fun x => g.east x y) (fun x => g.member x y)
  · dsimp [frontier]
    rw [List.ofFn_succ, g.west_blank]

theorem frontier_top (g : Grid ts initial final k) : g.frontier 0 = top k initial := by
  apply Frontier.ext
  · rfl
  · simp only [frontier, top, List.ofFn_succ, g.top_corner, Fin.val_zero, ↓reduceIte,
      Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, List.ofFn_const]
  · simp [frontier, top, g.top_empty]

theorem frontier_bottom (g : Grid ts initial final k) :
    g.frontier (Fin.last k) = bottom k final := by
  apply Frontier.ext
  · rfl
  · dsimp [frontier, bottom]
    rw [List.ofFn_succ', List.concat_eq_append]
    simp only [g.bottom_corner, Fin.val_last, ↓reduceIte]
    change (List.ofFn (fun x : Fin k => if x.val = k then (default, some final) else (default, none))) ++
      [(default, some final)] = List.replicate k (default, none) ++ [(default, some final)]
    have hh : (fun x : Fin k => if x.val = k then (default, some final) else (default, none)) =
        (fun _ : Fin k => (default, none) : Fin k → Corner Γ Q) := by
      funext x; simp [Nat.ne_of_lt x.isLt]
    rw [hh, List.ofFn_const]
  · simp [frontier, bottom, g.bottom_empty]

/-- Chain rows derived from the local array, then reuse the raw Square decoder. -/
theorem square (g : Grid ts initial final k) (hk : 0 < k) : Square ts initial final k := by
  have hr : ∀ y, Relation.ReflTransGen (Row ts) (g.frontier 0) (g.frontier y) := by
    intro y
    induction y using Fin.induction with
    | zero => exact .refl
    | succ y ih => exact ih.tail (g.row y)
  exact ⟨hk, by simpa only [g.frontier_top, g.frontier_bottom] using hr (Fin.last k)⟩

end Grid
end PeriodicDomino.Internal.HaltingToTiling.MachineTileArrays
