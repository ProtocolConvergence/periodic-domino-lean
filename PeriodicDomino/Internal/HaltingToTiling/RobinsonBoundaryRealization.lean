module

/-
Boundary signatures derived from actual first- and second-rank geometry.
The recursive words are conclusions here, not extra geometric hypotheses.
This module covers local windows; RobinsonSkeletonBoundary derives realization
at every rank conditional on an actual skeleton. RobinsonSkeletonGrowth and
RobinsonUnboundedSkeletons derive arbitrary-rank growth and existence.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonSecondRank
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonStripTransfer

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles
open StripTransfer

/-- Complete west-to-east port transmission through one tile. -/
def HorizontalThrough (t : Tile) : Prop := (data t).arrows.e = dual (data t).arrows.w

/-- Complete north-to-south port transmission through one tile. -/
def VerticalThrough (t : Tile) : Prop := (data t).arrows.s = dual (data t).arrows.n

instance (t : Tile) : Decidable (HorizontalThrough t) := inferInstanceAs (Decidable (_ = _))
instance (t : Tile) : Decidable (VerticalThrough t) := inferInstanceAs (Decidable (_ = _))

private theorem horizontalThrough_of_tails : ∀ t : Tile,
    (data t).arrows.n.2.1 = some false → (data t).arrows.s.2.1 = some false →
    HorizontalThrough t := by decide

private theorem verticalThrough_of_tails : ∀ t : Tile,
    (data t).arrows.w.2.1 = some false → (data t).arrows.e.2.1 = some false →
    VerticalThrough t := by decide

/-- Outward midpoint heads on the facing boundaries suffice for full-port
transmission. Supporting tiles need not themselves be crosses. -/
theorem horizontalThrough_of_heads {u v t : Tile}
    (hu : (data u).arrows.s.2.1 = some true) (hv : (data v).arrows.n.2.1 = some true)
    (hut : Vertical u t) (htv : Vertical t v) : HorizontalThrough t := by
  apply horizontalThrough_of_tails
  · change (data t).arrows.n = dual (data u).arrows.s at hut
    rw [hut]
    change reversePort (data u).arrows.s.2.1 = some false
    rw [hu]; rfl
  · have h := congrArg (fun e : Edge => (dual e).2.1) htv
    change (dual (data v).arrows.n).2.1 = (dual (dual (data t).arrows.s)).2.1 at h
    rw [dual_dual] at h
    change reversePort (data v).arrows.n.2.1 = (data t).arrows.s.2.1 at h
    rw [hv] at h
    exact h.symm

theorem verticalThrough_of_heads {l r t : Tile}
    (hl : (data l).arrows.e.2.1 = some true) (hr : (data r).arrows.w.2.1 = some true)
    (hlt : Horizontal l t) (htr : Horizontal t r) : VerticalThrough t := by
  apply verticalThrough_of_tails
  · change (data t).arrows.w = dual (data l).arrows.e at hlt
    rw [hlt]
    change reversePort (data l).arrows.e.2.1 = some false
    rw [hl]; rfl
  · have h := congrArg (fun e : Edge => (dual e).2.1) htr
    change (dual (data r).arrows.w).2.1 = (dual (dual (data t).arrows.e)).2.1 at h
    rw [dual_dual] at h
    change reversePort (data r).arrows.w.2.1 = (data t).arrows.e.2.1 at h
    rw [hr] at h
    exact h.symm

/-- Perpendicular cross support is a special case of boundary-head support. -/
theorem horizontalThrough_of_crosses (u : Tile) (hu : IsCross u)
    (v : Tile) (hv : IsCross v) (t : Tile) (hut : Vertical u t) (htv : Vertical t v) :
    HorizontalThrough t :=
  horizontalThrough_of_heads (cross_ports u hu).2.2.1 (cross_ports v hv).1 hut htv

theorem verticalThrough_of_crosses (l : Tile) (hl : IsCross l)
    (r : Tile) (hr : IsCross r) (t : Tile) (hlt : Horizontal l t) (htr : Horizontal t r) :
    VerticalThrough t :=
  verticalThrough_of_heads (cross_ports l hl).2.1 (cross_ports r hr).2.2.2.1 hlt htr

theorem HorizontalThrough.not_cross : ∀ t : Tile, HorizontalThrough t → ¬ IsCross t := by decide

theorem VerticalThrough.not_cross : ∀ t : Tile, VerticalThrough t → ¬ IsCross t := by decide

theorem HorizontalThrough.east_eq {a b : Tile} (hb : HorizontalThrough b)
    (hab : Horizontal a b) : (data b).arrows.e = (data a).arrows.e := by
  change (data b).arrows.w = dual (data a).arrows.e at hab
  change (data b).arrows.e = dual (data b).arrows.w at hb
  rw [hb, hab, dual_dual]

theorem VerticalThrough.south_eq {a b : Tile} (hb : VerticalThrough b)
    (hab : Vertical a b) : (data b).arrows.s = (data a).arrows.s := by
  change (data b).arrows.n = dual (data a).arrows.s at hab
  change (data b).arrows.s = dual (data b).arrows.n at hb
  rw [hb, hab, dual_dual]

theorem HorizontalThrough.west_eq {a b : Tile} (ha : HorizontalThrough a)
    (hab : Horizontal a b) : (data a).arrows.w = (data b).arrows.w := by
  change (data b).arrows.w = dual (data a).arrows.e at hab
  change (data a).arrows.e = dual (data a).arrows.w at ha
  rw [ha, dual_dual] at hab
  exact hab.symm

theorem VerticalThrough.north_eq {a b : Tile} (ha : VerticalThrough a)
    (hab : Vertical a b) : (data a).arrows.n = (data b).arrows.n := by
  change (data b).arrows.n = dual (data a).arrows.s at hab
  change (data a).arrows.s = dual (data a).arrows.n at ha
  rw [ha, dual_dual] at hab
  exact hab.symm

/-- Transmission over an arbitrary supported run. Establishing the support
from recursive supercross geometry is a separate obligation. -/
theorem horizontal_run (f : ℕ → Tile) (n : ℕ)
    (hedge : ∀ i, i < n → Horizontal (f i) (f (i + 1)))
    (hpass : ∀ i, i < n → HorizontalThrough (f (i + 1))) :
    (data (f n)).arrows.e = (data (f 0)).arrows.e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact ((hpass n (by omega)).east_eq (hedge n (by omega))).trans
      (ih (fun i hi => hedge i (by omega)) (fun i hi => hpass i (by omega)))

theorem vertical_run (f : ℕ → Tile) (n : ℕ)
    (hedge : ∀ i, i < n → Vertical (f i) (f (i + 1)))
    (hpass : ∀ i, i < n → VerticalThrough (f (i + 1))) :
    (data (f n)).arrows.s = (data (f 0)).arrows.s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact ((hpass n (by omega)).south_eq (hedge n (by omega))).trans
      (ih (fun i hi => hedge i (by omega)) (fun i hi => hpass i (by omega)))

/-- Actual east edge signatures, top to bottom. -/
def eastBoundary {n : ℕ} (g : Fin (n + 1) → Fin (n + 1) → Tile) : List Edge :=
  List.ofFn (fun y => (data (g (Fin.last n) y)).arrows.e)

/-- Actual south edge signatures, left to right. -/
def southBoundary {n : ℕ} (g : Fin (n + 1) → Fin (n + 1) → Tile) : List Edge :=
  List.ofFn (fun x => (data (g x (Fin.last n))).arrows.s)

private theorem clipped_rotation : ∀ (r s : Fin 4) (axis : Fin 2),
    (clippedCross r axis = clippedCross s 0 ∨ clippedCross r axis = clippedCross s 1) → r = s := by decide

/-- Rank-one boundary signatures follow from the complete macro stencil. -/
theorem MacroCross3.east_boundary {g : Fin 3 → Fin 3 → Tile} (hm : MacroCross3 g)
    (r : Fin 4) (hr : g 1 1 = clippedCross r 0 ∨ g 1 1 = clippedCross r 1) :
    eastBoundary g = (eastWord 1 r).map (fun t => (data t).arrows.e) := by
  obtain ⟨_, hne, _, hse, s, axis, he, _, _, hf, _⟩ := hm
  have hs : s = r := clipped_rotation s r axis (he ▸ hr)
  subst s
  change [(data (g 2 0)).arrows.e, (data (g 2 1)).arrows.e, (data (g 2 2)).arrows.e] =
    [(data (clippedCross 1 0)).arrows.e, (data (macroEast r)).arrows.e,
      (data (clippedCross 2 0)).arrows.e]
  rcases hne with hne | hne <;> rcases hse with hse | hse <;> rw [hne, hf, hse] <;> rfl

theorem MacroCross3.south_boundary {g : Fin 3 → Fin 3 → Tile} (hm : MacroCross3 g)
    (r : Fin 4) (hr : g 1 1 = clippedCross r 0 ∨ g 1 1 = clippedCross r 1) :
    southBoundary g = (southWord 1 r).map (fun t => (data t).arrows.s) := by
  obtain ⟨_, _, hsw, hse, s, axis, he, _, _, _, hh⟩ := hm
  have hs : s = r := clipped_rotation s r axis (he ▸ hr)
  subst s
  change [(data (g 0 2)).arrows.s, (data (g 1 2)).arrows.s, (data (g 2 2)).arrows.s] =
    [(data (clippedCross 3 0)).arrows.s, (data (macroSouth r)).arrows.s,
      (data (clippedCross 2 0)).arrows.s]
  rcases hsw with hsw | hsw <;> rcases hse with hse | hse <;> rw [hsw, hh, hse] <;> rfl

/-- Actual second-rank boundary realization. The child blocks provide the
recursive halves. Perpendicular crosses force transmission at the two middle
boundary tiles; no boundary-word equality is assumed. -/
theorem second_rank_boundaries {g : Fin 7 → Fin 7 → Tile}
    (hi : ∀ x y, (g x y).val < 40) (hg : GeometricPatch g)
    (hseed : g 0 0 = 2 ∨ g 0 0 = 3) (hzero : g 1 1 = 0 ∨ g 1 1 = 1) :
    ∃ (r : Fin 4) (axis : Fin 2), g 3 3 = clippedCross r axis ∧
      eastBoundary g = (eastWord 2 r).map (fun t => (data t).arrows.e) ∧
      southBoundary g = (southWord 2 r).map (fun t => (data t).arrows.s) := by
  obtain ⟨hnw, hne, hsw, hse, hneR, hswR, hseR, r, axis, he, _, _, hf, hh⟩ :=
    second_rank_nw hi hg hseed hzero
  have hc := quadrant_even_crosses hnw hne hsw hse
  have hpE := horizontalThrough_of_crosses (g 6 2) (hc 3 1) (g 6 4) (hc 3 2)
    (g 6 3) (hg.vertical 6 2) (hg.vertical 6 3)
  have hpS := verticalThrough_of_crosses (g 2 6) (hc 1 3) (g 4 6) (hc 2 3)
    (g 3 6) (hg.horizontal 2 6) (hg.horizontal 3 6)
  have hmidE : (data (g 6 3)).arrows.e = (data (macroEast r)).arrows.e :=
    (hpE.east_eq (show Horizontal (g 5 3) (g 6 3) from hg.horizontal 5 3)).trans
      (congrArg (fun t => (data t).arrows.e) hf)
  have hmidS : (data (g 3 6)).arrows.s = (data (macroSouth r)).arrows.s :=
    (hpS.south_eq (show Vertical (g 3 5) (g 3 6) from hg.vertical 3 5)).trans
      (congrArg (fun t => (data t).arrows.s) hh)
  refine ⟨r, axis, he, ?_, ?_⟩
  · calc
      eastBoundary g = eastBoundary (block3 g 4 0) ++ [(data (g 6 3)).arrows.e] ++
          eastBoundary (block3 g 4 4) := rfl
      _ = (eastWord 2 r).map (fun t => (data t).arrows.e) := by
        rw [hne.east_boundary 1 hneR, hse.east_boundary 2 hseR, hmidE]
        rfl
  · calc
      southBoundary g = southBoundary (block3 g 0 4) ++ [(data (g 3 6)).arrows.s] ++
          southBoundary (block3 g 4 4) := rfl
      _ = (southWord 2 r).map (fun t => (data t).arrows.s) := by
        rw [hsw.south_boundary 3 hswR, hse.south_boundary 2 hseR, hmidS]
        rfl

end PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles
