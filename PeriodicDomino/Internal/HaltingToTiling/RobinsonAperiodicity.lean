module

/-
Aperiodicity of the exact forty interior tiles. One arbitrary nonzero period
is excluded via the existing finite-strip conversion and a NEW periodic plane;
no second period of the original configuration is asserted. The finite block
alphabet retains the actual four-edge and exact-one bump constraints.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonUnboundedSkeletons
public import PeriodicDomino.Internal.PeriodicGridPlane

@[expose] public section

set_option autoImplicit false
open scoped Fin.CommRing

namespace PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles

open CrossSkeleton

private abbrev InteriorBlock := {q : Tile × Tile × Tile × Tile //
  q.1.val < 40 ∧ q.2.1.val < 40 ∧ q.2.2.1.val < 40 ∧ q.2.2.2.val < 40 ∧
  GeometricSquare q.1 q.2.1 q.2.2.1 q.2.2.2}

private def blockH (a b : InteriorBlock) : Prop :=
  a.val.2.1 = b.val.1 ∧ a.val.2.2.2 = b.val.2.2.1
private def blockV (a b : InteriorBlock) : Prop :=
  a.val.2.2.1 = b.val.1 ∧ a.val.2.2.2 = b.val.2.1

/-- All nonzero vectors are excluded, including skew, negative, and vertical
ones. Overlapping valid 2×2 blocks preserve coverage through period conversion. -/
theorem geometric_no_period {g : ℤ → ℤ → Tile} (hg : GeometricPlane g)
    (hi : ∀ x y, (g x y).val < 40) (dx dy : ℤ) (hne : dx ≠ 0 ∨ dy ≠ 0)
    (hp : ∀ x y, g (x + dx) (y + dy) = g x y) : False := by
  let f (x y : ℤ) : InteriorBlock :=
    ⟨(g x y, g (x + 1) y, g x (y + 1), g (x + 1) (y + 1)),
      hi _ _, hi _ _, hi _ _, hi _ _, hg x y⟩
  have hfH : ∀ x y, blockH (f x y) (f (x + 1) y) := fun _ _ => ⟨rfl, rfl⟩
  have hfV : ∀ x y, blockV (f x y) (f x (y + 1)) := fun _ _ => ⟨rfl, rfl⟩
  have hfp : ∀ x y, f (x + dx) (y + dy) = f x y := by
    intro x y
    apply Subtype.ext
    dsimp only [f]
    simp only [show x + dx + 1 = x + 1 + dx by omega,
      show y + dy + 1 = y + 1 + dy by omega, hp]
  obtain ⟨grid⟩ := finiteGrid_of_periodic_plane blockH blockV f hfH hfV dx dy hne hfp
  obtain ⟨F, w, h, hw, _, hH, hV, hperiod, _⟩ := grid.periodic_plane
  have hgeom : GeometricPlane (fun x y => (F x y).val.1) := by
    intro x y
    have hq := (F x y).property.2.2.2.2
    rw [(hH x y).1, (hV x y).1, (hH x y).2, (hV (x + 1) y).1] at hq
    exact hq
  exact no_horizontal_period hgeom (fun x y => (F x y).property.1) w hw
    (fun x y => congrArg (fun b : InteriorBlock => b.val.1) (hperiod x y))

/-- The actual full Kari/Robinson matching rules imply the geometric rules
used in the proof. There is no assumed hierarchy in this aperiodicity result. -/
theorem Plane.no_period {g : ℤ → ℤ → Tile} (hg : Plane g)
    (hi : ∀ x y, (g x y).val < 40) (dx dy : ℤ) (hne : dx ≠ 0 ∨ dy ≠ 0)
    (hp : ∀ x y, g (x + dx) (y + dy) = g x y) : False :=
  geometric_no_period (geometric_of_plane hg) hi dx dy hne hp

namespace ParentTorus

/-- Every positive rectangular interior torus is excluded, without size,
parity, injectivity, or a power-of-two hypothesis. -/
theorem GeometricValid.impossible {m n : ℕ} [NeZero m] [NeZero n]
    {g : Position m n → Tile} (hg : GeometricValid g) (hi : ∀ p, (g p).val < 40) : False := by
  let f (x y : ℤ) : Tile := g ((x : Fin m), (y : Fin n))
  have hf : GeometricPlane f := by
    intro x y
    simpa [f] using hg ((x : Fin m), (y : Fin n))
  apply no_horizontal_period hf (fun _ _ => hi _) m (NeZero.pos m)
  intro x y
  simp [f]

theorem Valid.impossible {m n : ℕ} [NeZero m] [NeZero n]
    {g : Position m n → Tile} (hg : Valid g) (hi : ∀ p, (g p).val < 40) : False :=
  hg.geometric.impossible hi

end ParentTorus

/-- A boundary tile must occur on every actual positive square torus. -/
theorem Toroidal.boundary_exists {n : ℕ} [NeZero n] {g : Fin n → Fin n → Tile}
    (hg : Toroidal g) : ∃ x y, IsBoundary (g x y) := by
  by_contra hb
  push Not at hb
  have hvalid : ParentTorus.Valid (fun p : Fin n × Fin n => g p.1 p.2) := by
    intro p
    simpa using hg p.1 p.2
  apply hvalid.impossible
  intro p
  have hn := hb p.1 p.2
  unfold IsBoundary at hn
  omega

end PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles
