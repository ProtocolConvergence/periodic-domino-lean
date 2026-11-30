module

/-
Local scale-two contraction for the exact Robinson/Kari arrows and corner labels.
This is NOT a desubstitution theorem for `Matches`: the even/even cross lattice
is a premise, and the contracted bump constraint is not established here.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles

def IsCross (t : Tile) : Prop := t.val < 16

def Horizontal (a b : Tile) : Prop := (data b).arrows.w = dual (data a).arrows.e
def Vertical (a b : Tile) : Prop := (data b).arrows.n = dual (data a).arrows.s
def Diagonal (a b : Tile) : Prop := (data b).nw = (data a).se

instance (t : Tile) : Decidable (IsCross t) := inferInstanceAs (Decidable (_ < _))
instance (a b : Tile) : Decidable (Horizontal a b) := inferInstanceAs (Decidable (_ = _))
instance (a b : Tile) : Decidable (Vertical a b) := inferInstanceAs (Decidable (_ = _))
instance (a b : Tile) : Decidable (Diagonal a b) := inferInstanceAs (Decidable (_ = _))

@[simp] theorem reversePort_reversePort (p : Port) : reversePort (reversePort p) = p := by
  cases p with
  | none => rfl
  | some b => cases b <;> rfl

@[simp] theorem dual_dual (e : Edge) : dual (dual e) = e := by
  rcases e with ⟨a, b, c⟩
  simp [dual]

private theorem reversePort_eq_tail (p : Port) :
    reversePort p = some true → p = some false := by
  cases p with
  | none => simp [reversePort]
  | some b => cases b <;> simp [reversePort]

/-- All crosses, protruding or clipped, have outward midpoint arrows and equal
NW/SE corner labels. These are checked against the actual finite transcription. -/
theorem cross_ports : ∀ t : Tile, IsCross t →
    (data t).arrows.n.2.1 = some true ∧
    (data t).arrows.e.2.1 = some true ∧
    (data t).arrows.s.2.1 = some true ∧
    (data t).arrows.w.2.1 = some true ∧ (data t).nw = (data t).se := by decide

private theorem horizontal_transparent : ∀ t : Tile,
    (data t).arrows.n.2.1 = some false → (data t).arrows.s.2.1 = some false →
    (data t).arrows.w = dual (data t).arrows.e := by decide

private theorem vertical_transparent : ∀ t : Tile,
    (data t).arrows.w.2.1 = some false → (data t).arrows.e.2.1 = some false →
    (data t).arrows.n = dual (data t).arrows.s := by decide

/-- Crosses on both sides perpendicular to a horizontal path force its middle
tile to transmit the complete edge, including auxiliary arrows. -/
theorem horizontal_contract {a b c u v : Tile}
    (hu : IsCross u) (hv : IsCross v) (hub : Vertical u b) (hbv : Vertical b v)
    (hab : Horizontal a b) (hbc : Horizontal b c) : Horizontal a c := by
  have hn : (data b).arrows.n.2.1 = some false := by
    rw [Vertical] at hub
    rw [hub]
    change reversePort (data u).arrows.s.2.1 = some false
    rw [(cross_ports u hu).2.2.1]
    rfl
  have hs : (data b).arrows.s.2.1 = some false := by
    apply reversePort_eq_tail
    have h := congrArg (fun e : Edge => e.2.1) hbv
    exact h.symm.trans (cross_ports v hv).1
  have ht := horizontal_transparent b hn hs
  exact hbc.trans (ht.symm.trans hab)

/-- The vertical version retains all three ports, not just the principal arrow. -/
theorem vertical_contract {a b c l r : Tile}
    (hl : IsCross l) (hr : IsCross r) (hlb : Horizontal l b) (hbr : Horizontal b r)
    (hab : Vertical a b) (hbc : Vertical b c) : Vertical a c := by
  have hw : (data b).arrows.w.2.1 = some false := by
    rw [Horizontal] at hlb
    rw [hlb]
    change reversePort (data l).arrows.e.2.1 = some false
    rw [(cross_ports l hl).2.1]
    rfl
  have he : (data b).arrows.e.2.1 = some false := by
    apply reversePort_eq_tail
    have h := congrArg (fun e : Edge => e.2.1) hbr
    exact h.symm.trans (cross_ports r hr).2.2.2.1
  have ht := vertical_transparent b hw he
  exact hbc.trans (ht.symm.trans hab)

theorem diagonal_contract {a b c : Tile} (hb : IsCross b)
    (hab : Diagonal a b) (hbc : Diagonal b c) : Diagonal a c :=
  hbc.trans ((cross_ports b hb).2.2.2.2.symm.trans hab)

/-- Only the arrow and diagonal-label constraints. No bump rule is hidden here. -/
def ArrowPlane (g : ℤ → ℤ → Tile) : Prop := ∀ x y,
  Horizontal (g x y) (g (x + 1) y) ∧
  Vertical (g x y) (g x (y + 1)) ∧
  Diagonal (g x y) (g (x + 1) (y + 1))

/-- The actual plane version of the existing four-tile matching predicate. -/
def Plane (g : ℤ → ℤ → Tile) : Prop := ∀ x y,
  Matches (g x y) (g (x + 1) y) (g x (y + 1)) (g (x + 1) (y + 1))

theorem Plane.arrowPlane {g : ℤ → ℤ → Tile} (hg : Plane g) : ArrowPlane g := by
  intro x y
  refine ⟨?_, ?_, (hg x y).2.2.1⟩
  · simpa only [Horizontal, sub_add_cancel] using (hg x (y - 1)).2.1
  · simpa only [Vertical, sub_add_cancel] using (hg (x - 1) y).1

def oddSample (g : ℤ → ℤ → Tile) (x y : ℤ) : Tile := g (2 * x + 1) (2 * y + 1)

/-- Conditional arrow/corner contraction. Establishing a suitable cross lattice
and restoring the coarse bump rule are separate, still-open obligations. -/
theorem oddSample_arrowPlane {g : ℤ → ℤ → Tile} (hg : ArrowPlane g)
    (hc : ∀ x y : ℤ, IsCross (g (2 * x) (2 * y))) : ArrowPlane (oddSample g) := by
  intro x y
  dsimp only [oddSample]
  have hx : 2 * (x + 1) = 2 * x + 1 + 1 := by ring
  have hy : 2 * (y + 1) = 2 * y + 1 + 1 := by ring
  refine ⟨?_, ?_, ?_⟩
  · have h := horizontal_contract (hc (x + 1) y) (hc (x + 1) (y + 1))
      (hg (2 * (x + 1)) (2 * y)).2.1
      (by simpa only [hy] using (hg (2 * (x + 1)) (2 * y + 1)).2.1)
      (by simpa only [hx] using (hg (2 * x + 1) (2 * y + 1)).1)
      (hg (2 * (x + 1)) (2 * y + 1)).1
    exact h
  · have h := vertical_contract (hc x (y + 1)) (hc (x + 1) (y + 1))
      (hg (2 * x) (2 * (y + 1))).1
      (by simpa only [hx] using (hg (2 * x + 1) (2 * (y + 1))).1)
      (by simpa only [hy] using (hg (2 * x + 1) (2 * y + 1)).2.1)
      (hg (2 * x + 1) (2 * (y + 1))).2.1
    exact h
  · apply diagonal_contract (hc (x + 1) (y + 1))
    · simpa only [hx, hy] using (hg (2 * x + 1) (2 * y + 1)).2.2
    · exact (hg (2 * (x + 1)) (2 * (y + 1))).2.2

end PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles
