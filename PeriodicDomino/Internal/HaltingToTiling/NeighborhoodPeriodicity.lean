module

/-
Finite-torus existence for the original single-vector neighborhood model.
The conversion keeps whole allowed 2×2 blocks, not a projection of their
constraints. It may choose a new configuration; it preserves no designated
occurrence or particular period vector in this direction.
-/
public import PeriodicDomino.Internal.HaltingToTiling.NeighborhoodEncoding
public import PeriodicDomino.Internal.PeriodicGridTorus

@[expose] public section

set_option autoImplicit false
open scoped Fin.CommRing

namespace PeriodicDomino.Internal.HaltingToTiling.NeighborhoodEncoding

/-- A positive square torus, with the same full allowed neighborhoods. -/
def ToroidalModel (blocks : Finset Square) : Prop :=
  ∃ k, ∃ s : Fin (k+1) → Fin (k+1) → ℕ,
    ∀ x y, (s x y, s (x+1) y, s x (y+1), s (x+1) (y+1)) ∈ blocks

private abbrev Block (blocks : Finset Square) := {q : Square // q ∈ blocks}
private def overlapH {blocks : Finset Square} (a b : Block blocks) : Prop :=
  a.val.2.1 = b.val.1 ∧ a.val.2.2.2 = b.val.2.2.1
private def overlapV {blocks : Finset Square} (a b : Block blocks) : Prop :=
  a.val.2.2.1 = b.val.1 ∧ a.val.2.2.2 = b.val.2.1

/-- Convert arbitrary skew/negative/vertical/nonprimitive periods using a
finite alphabet of full allowed blocks. All overlaps survive conversion. -/
theorem PeriodicModel.toroidal {blocks : Finset Square} (hs : PeriodicModel blocks) :
    ToroidalModel blocks := by
  classical
  obtain ⟨s, hs, dx, dy, hne, hp⟩ := hs
  let f (x y : ℤ) : Block blocks := ⟨square s x y, hs x y⟩
  have hH : ∀ x y, overlapH (f x y) (f (x+1) y) := fun _ _ => ⟨rfl, rfl⟩
  have hV : ∀ x y, overlapV (f x y) (f x (y+1)) := fun _ _ => ⟨rfl, rfl⟩
  have hperiod : ∀ x y, f (x+dx) (y+dy) = f x y := by
    intro x y
    apply Subtype.ext
    dsimp only [f, square]
    simp only [show x+dx+1 = x+1+dx by omega, show y+dy+1 = y+1+dy by omega, hp]
  obtain ⟨grid⟩ := finiteGrid_of_periodic_plane overlapH overlapV f hH hV dx dy hne hperiod
  obtain ⟨k, F, hH, hV⟩ := grid.square_torus
  refine ⟨k, fun x y => (F x y).val.1, ?_⟩
  intro x y
  have hm := (F x y).property
  change ((F x y).val.1, (F x y).val.2.1, (F x y).val.2.2.1, (F x y).val.2.2.2) ∈ blocks at hm
  rw [(hH x y).1, (hV x y).1, (hH x y).2, (hV (x+1) y).1] at hm
  exact hm

/-- Repeat a torus; this direction exhibits its side length as a period. -/
theorem ToroidalModel.periodic {blocks : Finset Square} (hs : ToroidalModel blocks) :
    PeriodicModel blocks := by
  obtain ⟨k, s, hs⟩ := hs
  refine ⟨fun x y => s (x : Fin (k+1)) (y : Fin (k+1)), ?_,
    (k+1 : ℕ), 0, Or.inl (by omega), ?_⟩
  · intro x y
    simpa only [square, Int.cast_add, Int.cast_one] using hs (x : Fin (k+1)) (y : Fin (k+1))
  · intro x y
    simp only [Int.cast_add, Int.cast_natCast, Fin.natCast_self, add_zero]

theorem periodicModel_iff_toroidalModel (blocks : Finset Square) :
    PeriodicModel blocks ↔ ToroidalModel blocks := ⟨PeriodicModel.toroidal, ToroidalModel.periodic⟩

theorem pdp_iff_toroidalModel (blocks : Finset Square) (h : NwUnique blocks) :
    PeriodicDomino.Wang.PDP (compile blocks h) ↔ ToroidalModel blocks :=
  (periodicModel_iff_pdp blocks h).symm.trans (periodicModel_iff_toroidalModel blocks)

end PeriodicDomino.Internal.HaltingToTiling.NeighborhoodEncoding
