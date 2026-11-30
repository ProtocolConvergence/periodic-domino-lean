module

/-
Decode an actual finite H-board window into the existing raw machine Square.
Only local palette/port constraints and the B-border shape are inputs. In
particular there is no stored machine run or supplied Square certificate.
-/
public import PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles
public import PeriodicDomino.Internal.HaltingToTiling.MachineTileArrays

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles

open MachineTiles

variable {Γ Q : Type} [Inhabited Γ]

/-- Outer side k+2. The A layer is retained, but its matching is unnecessary
for this local decoder: the later forcing theorem supplies the B shape. -/
structure Board (ts : List (MachineTileAlphabet.Tile Γ Q)) (initial final : Q) (k : ℕ) where
  tile : ℕ → ℕ → Tile Γ Q
  allowed : ∀ x y, x ≤ k+1 → y ≤ k+1 → Allowed ts (tile x y)
  shape : ∀ x y (hx : x ≤ k+1) (hy : y ≤ k+1),
    (tile x y).1.2 = BoardBorderTiles.board (⟨x, by omega⟩ : Fin (k+2)) ⟨y, by omega⟩
  horizontal : ∀ x y, x ≤ k → y ≤ k+1 →
    (data default initial final (tile (x+1) y)).w = (data default initial final (tile x y)).e
  vertical : ∀ x y, x ≤ k+1 → y ≤ k →
    (data default initial final (tile x (y+1))).n = (data default initial final (tile x y)).s
  diagonal : ∀ x y, x ≤ k → y ≤ k →
    (data default initial final (tile (x+1) (y+1))).nw = (data default initial final (tile x y)).se

namespace Board

variable {ts : List (MachineTileAlphabet.Tile Γ Q)} {initial final : Q} {k : ℕ}

def port (b : Board ts initial final k) (x y : ℕ) : Data Γ Q := data default initial final (b.tile x y)

theorem tag (b : Board ts initial final k) (x y : ℕ) (hx : x ≤ k+1) (hy : y ≤ k+1) :
    (b.tile x y).1.2 =
      if y = 0 then (if x = 0 then .nw else if x = k+1 then .ne else .north)
      else if x = 0 then (if y = k+1 then .sw else .west)
      else if x = k+1 then (if y = k+1 then .se else .east)
      else if y = k+1 then .south else if y ≤ x then .down else .up := by
  simpa only [BoardBorderTiles.board, Nat.add_right_cancel_iff] using b.shape x y hx hy

theorem port_border (b : Board ts initial final k) {x y : ℕ} (hx : x ≤ k+1) (hy : y ≤ k+1)
    {t : BoardBorderTiles.Tile} (ht : (b.tile x y).1.2 = t) (hi : ¬ BoardBorderTiles.Internal t) :
    b.port x y = border default initial final t := by
  have hp := border_payload (b.allowed x y hx hy) (by simpa only [ht] using hi)
  simp only [port, data, hp, ht]

theorem inside (b : Board ts initial final k) {x y : ℕ}
    (hx0 : 0 < x) (hx : x ≤ k) (hy0 : 0 < y) (hy : y ≤ k) :
    ∃ m, (b.tile x y).2 = some m ∧ m ∈ ts := by
  apply internal_payload (b.allowed x y (by omega) (by omega))
  rw [b.tag x y (by omega) (by omega)]
  simp only [show y ≠ 0 by omega, show x ≠ 0 by omega, show x ≠ k+1 by omega,
    show y ≠ k+1 by omega, if_false]
  split <;> simp [BoardBorderTiles.Internal]

theorem north_port (b : Board ts initial final k) (x : ℕ) (hx : x ≤ k) :
    b.port x 0 = border default initial final (if x = 0 then .nw else .north) := by
  apply b.port_border (by omega) (by omega)
  · simpa [show x ≠ k+1 by omega] using b.tag x 0 (by omega) (by omega)
  · split <;> simp [BoardBorderTiles.Internal]

theorem west_port (b : Board ts initial final k) (y : ℕ) (hy0 : 0 < y) (hy : y ≤ k) :
    b.port 0 y = border default initial final .west := by
  apply b.port_border (by omega) (by omega)
  · simpa [show y ≠ 0 by omega, show y ≠ k+1 by omega] using
      b.tag 0 y (by omega) (by omega)
  · simp [BoardBorderTiles.Internal]

theorem east_port (b : Board ts initial final k) (y : ℕ) (hy0 : 0 < y) (hy : y ≤ k) :
    b.port (k+1) y = border default initial final .east := by
  apply b.port_border (by omega) (by omega)
  · simpa [show y ≠ 0 by omega, show y ≠ k+1 by omega] using b.tag (k+1) y (by omega) (by omega)
  · simp [BoardBorderTiles.Internal]

theorem south_port (b : Board ts initial final k) (x : ℕ) (hx0 : 0 < x) (hx : x ≤ k+1) :
    b.port x (k+1) = border default initial final (if x = k+1 then .se else .south) := by
  apply b.port_border (by omega) (by omega)
  · simpa [show x ≠ 0 by omega] using
      b.tag x (k+1) (by omega) (by omega)
  · split <;> simp [BoardBorderTiles.Internal]

/-- There is no zero-area initialized/accepting board when the states differ. -/
theorem zero_endpoints (b : Board ts initial final 0) : initial = final := by
  have hd := b.diagonal 0 0 (by omega) (by omega)
  change (b.port 1 1).nw = (b.port 0 0).se at hd
  rw [b.north_port 0 (by omega), b.south_port 1 (by omega) (by omega)] at hd
  simpa [border] using hd.symm

/-- Read actual ports. Missing corners are totalized only for convenience;
local matching with a genuine internal payload identifies every used corner. -/
def corner (b : Board ts initial final k) (x y : Fin (k+1)) : Corner Γ Q :=
  (b.port x.val y.val).se.getD (default, none)

def north (b : Board ts initial final k) (x : Fin k) (y : Fin (k+1)) : Option Q :=
  (b.port (x.val+1) y.val).s

def east (b : Board ts initial final k) (x : Fin (k+1)) (y : Fin k) : Option Q :=
  (b.port x.val (y.val+1)).e

theorem member (b : Board ts initial final k) (x y : Fin k) :
    (b.corner x.castSucc y.castSucc, b.north x y.castSucc, b.east x.castSucc y,
      b.corner x.succ y.succ, b.east x.succ y, b.north x y.succ) ∈ ts := by
  obtain ⟨m, hp, hm⟩ := b.inside (x := x.val+1) (y := y.val+1)
    (by omega) (by omega) (by omega) (by omega)
  have hd := congrArg (fun c : Option (Corner Γ Q) => c.getD (default, none))
    (b.diagonal x.val y.val (by omega) (by omega))
  have hn := b.vertical (x.val+1) y.val (by omega) (by omega)
  have hw := b.horizontal x.val (y.val+1) (by omega) (by omega)
  change (b.port (x.val+1) (y.val+1)).nw.getD _ = _ at hd
  change (b.port (x.val+1) (y.val+1)).n = _ at hn
  change (b.port (x.val+1) (y.val+1)).w = _ at hw
  have hport : b.port (x.val+1) (y.val+1) = lift m := by simp only [port, data, hp]
  rw [hport] at hd hn hw
  change m.1 = (b.port x.val y.val).se.getD (default, none) at hd
  change m.2.1 = (b.port (x.val+1) y.val).s at hn
  change m.2.2.1 = (b.port x.val (y.val+1)).e at hw
  simpa only [corner, north, east, Fin.val_castSucc, Fin.val_succ, hport, lift,
    Option.getD_some, ← hd, ← hn, ← hw] using hm

theorem west_empty (b : Board ts initial final k) (y : Fin k) : b.east 0 y = none := by
  dsimp [east]
  rw [b.west_port (y.val+1) (by omega) (by omega)]
  rfl

theorem east_empty (b : Board ts initial final k) (y : Fin k) : b.east (Fin.last k) y = none := by
  have h := b.horizontal k (y.val+1) (by omega) (by omega)
  change (b.port (k+1) (y.val+1)).w = b.east (Fin.last k) y at h
  rw [b.east_port (y.val+1) (by omega) (by omega)] at h
  exact h.symm

theorem west_blank (b : Board ts initial final k) (y : Fin k) :
    b.corner 0 y.succ = (default, none) := by
  dsimp [corner]
  rw [b.west_port (y.val+1) (by omega) (by omega)]
  rfl

theorem east_blank (b : Board ts initial final k) (y : Fin k) :
    b.corner (Fin.last k) y.castSucc = (default, none) := by
  have h := b.diagonal k y.val (by omega) (by omega)
  change (b.port (k+1) (y.val+1)).nw = (b.port k y.val).se at h
  rw [b.east_port (y.val+1) (by omega) (by omega)] at h
  dsimp [corner]
  rw [← h]
  rfl

theorem top_corner (b : Board ts initial final k) (x : Fin (k+1)) :
    b.corner x 0 = if x.val = 0 then (default, some initial) else (default, none) := by
  dsimp [corner]
  rw [b.north_port x.val (by omega)]
  split <;> rfl

theorem bottom_corner (b : Board ts initial final k) (x : Fin (k+1)) :
    b.corner x (Fin.last k) = if x.val = k then (default, some final) else (default, none) := by
  have h := b.diagonal x.val k (by omega) (by omega)
  change (b.port (x.val+1) (k+1)).nw = (b.port x.val k).se at h
  rw [b.south_port (x.val+1) (by omega) (by omega)] at h
  dsimp [corner]
  rw [← h]
  by_cases hx : x.val = k
  · simp [hx, border]
  · simp [hx, border]

theorem top_empty (b : Board ts initial final k) (x : Fin k) : b.north x 0 = none := by
  dsimp [north]
  rw [b.north_port (x.val+1) (by omega)]
  simp [border]

theorem bottom_empty (b : Board ts initial final k) (x : Fin k) :
    b.north x (Fin.last k) = none := by
  have h := b.vertical (x.val+1) k (by omega) (by omega)
  change (b.port (x.val+1) (k+1)).n = b.north x (Fin.last k) at h
  rw [b.south_port (x.val+1) (by omega) (by omega)] at h
  have hx : x.val+1 ≠ k+1 := by omega
  simpa only [hx, if_false, border] using h.symm

def grid (b : Board ts initial final k) : MachineTileArrays.Grid ts initial final k where
  corner := b.corner
  north := b.north
  east := b.east
  member := b.member
  west_empty := b.west_empty
  east_empty := b.east_empty
  west_blank := b.west_blank
  east_blank := b.east_blank
  top_corner := b.top_corner
  bottom_corner := b.bottom_corner
  top_empty := b.top_empty
  bottom_empty := b.bottom_empty

theorem square (b : Board ts initial final k) (hk : 0 < k) :
    MachineTileSquares.Square ts initial final k := b.grid.square hk

end Board
end PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles
