module

/-
Forward overlay on a real same-size A/B board. Three shared outgoing wire
fields define all incoming ports by MODULAR predecessors. Once actual tile
data agrees with these fields, every seam follows by modular cancellation.
-/
public import PeriodicDomino.Internal.HaltingToTiling.MachineSquareArrays
public import PeriodicDomino.Internal.HaltingToTiling.MachineBoardForcing

@[expose] public section

set_option autoImplicit false
open scoped Fin.CommRing

namespace PeriodicDomino.Internal.HaltingToTiling.MachineBoardOverlay

open MachineTiles MachineTileArrays MachineBoardTiles

variable {Γ Q : Type} [Inhabited Γ]
variable {ts : List (MachineTileAlphabet.Tile Γ Q)} {initial final : Q} {k : ℕ}

abbrev middle (i : Fin k) : Fin (k+2) := i.castSucc.succ

@[simp] theorem edgeCases_zero {α : Type} (lo : Fin (k+1) → α) (hi : α) :
    Fin.lastCases hi lo (0 : Fin (k+2)) = lo 0 := by
  change Fin.lastCases hi lo (Fin.castSucc (0 : Fin (k+1))) = lo 0
  rw [Fin.lastCases_castSucc]

@[simp] theorem edgeCases_middle {α : Type} (lo : Fin (k+1) → α) (hi : α) (i : Fin k) :
    Fin.lastCases hi lo (middle i) = lo i.succ := by
  change Fin.lastCases hi lo i.succ.castSucc = lo i.succ
  rw [Fin.lastCases_castSucc]

/-- Zero, the k interior indices, and the final border index. -/
def frameCases {α : Type} (lo : α) (mid : Fin k → α) (hi : α) : Fin (k+2) → α :=
  Fin.lastCases hi (Fin.cases lo mid)

@[simp] theorem frameCases_zero {α : Type} (lo : α) (mid : Fin k → α) (hi : α) :
    frameCases lo mid hi 0 = lo := by
  change frameCases lo mid hi (Fin.castSucc (0 : Fin (k+1))) = lo
  simp [frameCases]

@[simp] theorem frameCases_middle {α : Type} (lo : α) (mid : Fin k → α) (hi : α) (i : Fin k) :
    frameCases lo mid hi (middle i) = mid i := by simp [frameCases, middle]

@[simp] theorem frameCases_last {α : Type} (lo : α) (mid : Fin k → α) (hi : α) :
    frameCases lo mid hi (Fin.last (k+1)) = hi := by simp [frameCases]

theorem frame_induction {P : Fin (k+2) → Prop} (h0 : P 0)
    (hm : ∀ i, P (middle i)) (hl : P (Fin.last (k+1))) : ∀ x, P x := by
  intro x
  exact Fin.lastCases hl (fun i => Fin.cases h0 hm i) x

@[simp] theorem prev_zero : (0 : Fin (k+2)) - 1 = Fin.last (k+1) := by
  apply Fin.ext
  simp only [zero_sub, Fin.coe_neg_one, Fin.val_last]

@[simp] theorem neg_one_last : (-1 : Fin (k+2)) = Fin.last (k+1) := by
  simpa only [zero_sub] using (prev_zero (k := k))

@[simp] theorem prev_middle (i : Fin k) : middle i - 1 = i.castSucc.castSucc := by
  apply Fin.ext
  rw [Fin.val_sub_one_of_ne_zero (by intro h; have := congrArg Fin.val h; simp [middle] at this)]
  simp [middle]

@[simp] theorem prev_last : (Fin.last (k+1) : Fin (k+2)) - 1 = (Fin.last k).castSucc := by
  apply Fin.ext
  rw [Fin.val_sub_one_of_ne_zero (by intro h; have := congrArg Fin.val h; simp at this)]
  simp

def cell (g : Grid ts initial final k) (i j : Fin k) : MachineTileAlphabet.Tile Γ Q :=
  (g.corner i.castSucc j.castSucc, g.north i j.castSucc, g.east i.castSucc j,
    g.corner i.succ j.succ, g.east i.succ j, g.north i j.succ)

def payload (g : Grid ts initial final k) (x y : Fin (k+2)) : Option (MachineTileAlphabet.Tile Γ Q) :=
  frameCases (fun _ => none) (fun i => frameCases none (fun j => some (cell g i j)) none)
    (fun _ => none) x y

def overlay (g : Grid ts initial final k) (a : Fin (k+2) → Fin (k+2) → BoardScaffold.Tile)
    (x y : Fin (k+2)) : MachineBoardTiles.Tile Γ Q := (a x y, payload g x y)

/-- SE corners are present exactly in the northwest (k+1)×(k+1) region. -/
def cornerWire (g : Grid ts initial final k) (x y : Fin (k+2)) : Option (Corner Γ Q) :=
  Fin.lastCases (fun _ => none)
    (fun i => Fin.lastCases none (fun j => some (g.corner i j))) x y

/-- Horizontal signals use k internal rows and k+1 interface columns. -/
def eastWire (g : Grid ts initial final k) (x y : Fin (k+2)) : Option Q :=
  Fin.lastCases (fun _ => none) (fun i => frameCases none (fun j => g.east i j) none) x y

/-- Vertical signals use k internal columns and k+1 interface rows. -/
def southWire (g : Grid ts initial final k) (x y : Fin (k+2)) : Option Q :=
  frameCases (fun _ => none) (fun i => Fin.lastCases none (fun j => g.north i j))
    (fun _ => none) x y

@[simp] theorem cornerWire_cast (g : Grid ts initial final k) (x y : Fin (k+1)) :
    cornerWire g x.castSucc y.castSucc = some (g.corner x y) := by simp [cornerWire]
@[simp] theorem cornerWire_last_left (g : Grid ts initial final k) (y : Fin (k+2)) :
    cornerWire g (Fin.last (k+1)) y = none := by simp [cornerWire]
@[simp] theorem cornerWire_last_right (g : Grid ts initial final k) (x : Fin (k+2)) :
    cornerWire g x (Fin.last (k+1)) = none := by
  cases x using Fin.lastCases <;> simp [cornerWire]

@[simp] theorem eastWire_cast_middle (g : Grid ts initial final k) (x : Fin (k+1)) (y : Fin k) :
    eastWire g x.castSucc (middle y) = g.east x y := by simp [eastWire]
@[simp] theorem eastWire_last_left (g : Grid ts initial final k) (y : Fin (k+2)) :
    eastWire g (Fin.last (k+1)) y = none := by simp [eastWire]
@[simp] theorem eastWire_zero_right (g : Grid ts initial final k) (x : Fin (k+2)) :
    eastWire g x 0 = none := by cases x using Fin.lastCases <;> simp [eastWire]
@[simp] theorem eastWire_last_right (g : Grid ts initial final k) (x : Fin (k+2)) :
    eastWire g x (Fin.last (k+1)) = none := by cases x using Fin.lastCases <;> simp [eastWire]

@[simp] theorem southWire_middle_cast (g : Grid ts initial final k) (x : Fin k) (y : Fin (k+1)) :
    southWire g (middle x) y.castSucc = g.north x y := by simp [southWire]
@[simp] theorem southWire_zero_left (g : Grid ts initial final k) (y : Fin (k+2)) :
    southWire g 0 y = none := by simp [southWire]
@[simp] theorem southWire_last_left (g : Grid ts initial final k) (y : Fin (k+2)) :
    southWire g (Fin.last (k+1)) y = none := by simp [southWire]
@[simp] theorem southWire_last_right (g : Grid ts initial final k) (x : Fin (k+2)) :
    southWire g x (Fin.last (k+1)) = none := by
  apply frame_induction (P := fun x => southWire g x (Fin.last (k+1)) = none)
  · simp
  · intro i; simp [southWire]
  · simp

/-- These predecessors are modular Fin subtraction, never truncated Nat subtraction. -/
def wireData (g : Grid ts initial final k) (x y : Fin (k+2)) : Data Γ Q :=
  ⟨cornerWire g (x-1) (y-1), southWire g x (y-1), eastWire g (x-1) y,
    cornerWire g x y, eastWire g x y, southWire g x y⟩

theorem overlay_allowed (g : Grid ts initial final k)
    {a : Fin (k+2) → Fin (k+2) → BoardScaffold.Tile} (ha : BoardScaffold.Toroidal a)
    (hb : ∀ x y, (a x y).2 = BoardBorderTiles.board x y) :
    ∀ x y, Allowed ts (overlay g a x y) := by
  have hne : ∀ i : Fin k, i.val ≠ k := fun i => Nat.ne_of_lt i.isLt
  refine frame_induction ?_ (fun i => ?_) ?_
  all_goals refine frame_induction ?_ (fun j => ?_) ?_
  all_goals simp [Allowed, overlay, payload, ha.1, hb, BoardBorderTiles.board,
    BoardBorderTiles.Internal, middle, hne, cell, g.member]
  all_goals omega

theorem data_overlay (g : Grid ts initial final k)
    {a : Fin (k+2) → Fin (k+2) → BoardScaffold.Tile}
    (hb : ∀ x y, (a x y).2 = BoardBorderTiles.board x y) :
    ∀ x y, data default initial final (overlay g a x y) = wireData g x y := by
  have hne : ∀ i : Fin k, i.val ≠ k := fun i => Nat.ne_of_lt i.isLt
  refine frame_induction ?_ (fun i => ?_) ?_
  all_goals refine frame_induction ?_ (fun j => ?_) ?_
  all_goals simp [overlay, payload, data, wireData, cornerWire, eastWire, southWire,
    hb, BoardBorderTiles.board, border,
    lift, cell, hne, g.top_corner, g.bottom_corner, g.west_blank, g.east_blank,
    g.top_empty, g.bottom_empty, g.west_empty, g.east_empty]

/-- All matching, including each one-axis and two-axis wrap, is cancellation
in the shared toroidal wire fields. The original scaffold is retained verbatim. -/
theorem overlay_toroidal (g : Grid ts initial final k)
    {a : Fin (k+2) → Fin (k+2) → BoardScaffold.Tile} (ha : BoardScaffold.Toroidal a)
    (hb : ∀ x y, (a x y).2 = BoardBorderTiles.board x y) :
    Toroidal ts initial final (overlay g a) := by
  refine ⟨overlay_allowed g ha hb, ha, ?_⟩
  intro x y
  simp only [data_overlay g hb, wireData, add_sub_cancel_right, and_self]

/-- Forward square→actual H torus, conditional only on an actual same-size
scaffold board, not an assumed all-size family. -/
theorem torus_of_square {a : Fin (k+2) → Fin (k+2) → BoardScaffold.Tile}
    (ha : BoardScaffold.Toroidal a) (hb : ∀ x y, (a x y).2 = BoardBorderTiles.board x y)
    (hs : MachineTileSquares.Square ts initial final k) :
    ∃ h : Fin (k+2) → Fin (k+2) → MachineBoardTiles.Tile Γ Q,
      (∀ x y, (h x y).1 = a x y) ∧ Toroidal ts initial final h := by
  obtain ⟨g⟩ := grid_of_square hs
  exact ⟨overlay g a, fun _ _ => rfl, overlay_toroidal g ha hb⟩

end PeriodicDomino.Internal.HaltingToTiling.MachineBoardOverlay
