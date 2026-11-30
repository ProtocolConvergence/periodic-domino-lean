module

/-
Read a genuine doubly periodic plane from a finite commuting constraint grid.
Combined with PeriodicGrid, this may SELECT A NEW tiling from an originally
singly periodic one. It does not add a period to the original configuration.
-/
public import PeriodicDomino.Internal.PeriodicGrid

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal

/-- Reverse enumeration of a common periodic orbit preserves both actual
edge constraints and closes both wraparound seams. -/
theorem FiniteGrid.periodic_plane {A : Type} {H V : A → A → Prop} (g : FiniteGrid A H V) :
    ∃ (f : ℤ → ℤ → A) (w h : ℕ), 0 < w ∧ 0 < h ∧
      (∀ x y, H (f x y) (f (x + 1) y)) ∧
      (∀ x y, V (f x y) (f x (y + 1))) ∧
      (∀ x y, f (x + w) y = f x y) ∧ (∀ x y, f x (y + h) = f x y) := by
  obtain ⟨z, w, h, hw, hh, hl, hr⟩ :=
    finite_commuting_maps_common_periodic_point g.west g.north g.commute
  let node (x y : ℤ) : g.Node :=
    reverseOrbit g.west (reverseOrbit g.north z (torusIndex h hh y)) (torusIndex w hw x)
  have hwest (x y : ℤ) : node (x - 1) y = g.west (node x y) := by
    have hl' : g.west^[w] (reverseOrbit g.north z (torusIndex h hh y)) =
        reverseOrbit g.north z (torusIndex h hh y) := by
      unfold reverseOrbit
      rw [(g.commute.iterate_iterate w _).eq, hl]
    dsimp only [node]
    rw [← torusPred_index, reverseOrbit_pred g.west _ hl']
  have hnorth (x y : ℤ) : node x (y - 1) = g.north (node x y) := by
    dsimp only [node]
    rw [← torusPred_index, reverseOrbit_pred g.north z hr]
    exact (g.commute.iterate_left _).eq _
  refine ⟨fun x y => g.label (node x y), w, h, hw, hh, ?_, ?_, ?_, ?_⟩
  · intro x y
    have he := g.horizontal (node (x + 1) y)
    rw [← hwest] at he
    simpa only [add_sub_cancel_right] using he
  · intro x y
    have he := g.vertical (node x (y + 1))
    rw [← hnorth] at he
    simpa only [add_sub_cancel_right] using he
  · intro x y
    simp only [node, torusIndex_add]
  · intro x y
    simp only [node, torusIndex_add]

end PeriodicDomino.Internal
