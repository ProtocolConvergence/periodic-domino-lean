module

/-
Conditional geometry of actual recursive cross skeletons. The predicate records
only actual root crosses and their four recursively located, oriented children.
Boundary heads, corridor transparency and signatures are not certificate fields.
Existence/growth of arbitrary-rank skeletons is a separate obligation.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonBoundaryRealization
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonParents

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles
namespace CrossSkeleton

structure CardinalPlane (g : ℤ → ℤ → Tile) : Prop where
  horizontal : ∀ x y, Horizontal (g x y) (g (x + 1) y)
  vertical : ∀ x y, Vertical (g x y) (g x (y + 1))

theorem cardinal_of_plane {g : ℤ → ℤ → Tile} (hg : Plane g) : CardinalPlane g :=
  ⟨fun x y => (hg.arrowPlane x y).1, fun x y => (hg.arrowPlane x y).2.1⟩

def radius : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * radius k + 1

theorem radius_add_one (k : ℕ) : radius k + 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [radius, pow_succ]; omega

/-- Bump bits are unrestricted here: this predicate isolates conditional
geometry. A growth theorem starting at bumped leaves must prove their presence. -/
def Skeleton (g : ℤ → ℤ → Tile) : ℕ → Fin 4 → ℤ → ℤ → Prop
  | 0, r, x, y => IsCross (g x y) ∧ crossRotation (g x y) = r
  | k + 1, r, x, y => IsCross (g x y) ∧ crossRotation (g x y) = r ∧
      Skeleton g k 0 (x - (radius k + 1 : ℕ)) (y - (radius k + 1 : ℕ)) ∧
      Skeleton g k 1 (x + (radius k + 1 : ℕ)) (y - (radius k + 1 : ℕ)) ∧
      Skeleton g k 2 (x + (radius k + 1 : ℕ)) (y + (radius k + 1 : ℕ)) ∧
      Skeleton g k 3 (x - (radius k + 1 : ℕ)) (y + (radius k + 1 : ℕ))

theorem Skeleton.root {g : ℤ → ℤ → Tile} {k : ℕ} {r : Fin 4} {x y : ℤ}
    (h : Skeleton g k r x y) : IsCross (g x y) := by
  cases k <;> exact h.1

/-- Every physical position on all four boundaries has an outward midpoint. -/
structure BoundaryHeads (g : ℤ → ℤ → Tile) (R : ℕ) (x y : ℤ) : Prop where
  north : ∀ t : ℤ, -(R : ℤ) ≤ t → t ≤ R →
    (data (g (x + t) (y - R))).arrows.n.2.1 = some true
  east : ∀ t : ℤ, -(R : ℤ) ≤ t → t ≤ R →
    (data (g (x + R) (y + t))).arrows.e.2.1 = some true
  south : ∀ t : ℤ, -(R : ℤ) ≤ t → t ≤ R →
    (data (g (x + t) (y + R))).arrows.s.2.1 = some true
  west : ∀ t : ℤ, -(R : ℤ) ≤ t → t ≤ R →
    (data (g (x - R) (y + t))).arrows.w.2.1 = some true

/-- The four child frames support EVERY noncentral point on all four axes.
No cross lattice or port-transmission certificate is supplied. -/
theorem child_heads_support {g : ℤ → ℤ → Tile} (hg : CardinalPlane g)
    (R : ℕ) (x y : ℤ)
    (hnw : BoundaryHeads g R (x - (R + 1 : ℕ)) (y - (R + 1 : ℕ)))
    (hne : BoundaryHeads g R (x + (R + 1 : ℕ)) (y - (R + 1 : ℕ)))
    (hse : BoundaryHeads g R (x + (R + 1 : ℕ)) (y + (R + 1 : ℕ)))
    (hsw : BoundaryHeads g R (x - (R + 1 : ℕ)) (y + (R + 1 : ℕ)))
    (t : ℕ) (ht : 0 < t) (hT : t ≤ 2 * R + 1) :
    HorizontalThrough (g (x + t) y) ∧ HorizontalThrough (g (x - t) y) ∧
    VerticalThrough (g x (y + t)) ∧ VerticalThrough (g x (y - t)) := by
  have hpos : -(R : ℤ) ≤ (t : ℤ) - (R + 1 : ℕ) ∧ (t : ℤ) - (R + 1 : ℕ) ≤ R := by omega
  have hneg : -(R : ℤ) ≤ (R + 1 : ℕ) - (t : ℤ) ∧ (R + 1 : ℕ) - (t : ℤ) ≤ R := by omega
  constructor
  · apply horizontalThrough_of_heads (u := g (x + t) (y - 1)) (v := g (x + t) (y + 1))
    · convert hne.south _ hpos.1 hpos.2 using 1
      congr 6 <;> omega
    · convert hse.north _ hpos.1 hpos.2 using 1
      congr 6 <;> omega
    · simpa using hg.vertical (x + t) (y - 1)
    · exact hg.vertical (x + t) y
  constructor
  · apply horizontalThrough_of_heads (u := g (x - t) (y - 1)) (v := g (x - t) (y + 1))
    · convert hnw.south _ hneg.1 hneg.2 using 1
      congr 6 <;> omega
    · convert hsw.north _ hneg.1 hneg.2 using 1
      congr 6 <;> omega
    · simpa using hg.vertical (x - t) (y - 1)
    · exact hg.vertical (x - t) y
  constructor
  · apply verticalThrough_of_heads (l := g (x - 1) (y + t)) (r := g (x + 1) (y + t))
    · convert hsw.east _ hpos.1 hpos.2 using 1
      congr 6 <;> omega
    · convert hse.west _ hpos.1 hpos.2 using 1
      congr 6 <;> omega
    · simpa using hg.horizontal (x - 1) (y + t)
    · exact hg.horizontal x (y + t)
  · apply verticalThrough_of_heads (l := g (x - 1) (y - t)) (r := g (x + 1) (y - t))
    · convert hnw.east _ hneg.1 hneg.2 using 1
      congr 6 <;> omega
    · convert hne.west _ hneg.1 hneg.2 using 1
      congr 6 <;> omega
    · simpa using hg.horizontal (x - 1) (y - t)
    · exact hg.horizontal x (y - t)

/-- Four-direction full-edge propagation over arbitrary transparent axes. -/
theorem axis_edges {g : ℤ → ℤ → Tile} (hg : CardinalPlane g) (N : ℕ) (x y : ℤ)
    (hs : ∀ t : ℕ, 0 < t → t ≤ N →
      HorizontalThrough (g (x + t) y) ∧ HorizontalThrough (g (x - t) y) ∧
      VerticalThrough (g x (y + t)) ∧ VerticalThrough (g x (y - t)))
    (t : ℕ) : t ≤ N →
    (data (g (x + t) y)).arrows.e = (data (g x y)).arrows.e ∧
    (data (g (x - t) y)).arrows.w = (data (g x y)).arrows.w ∧
    (data (g x (y + t))).arrows.s = (data (g x y)).arrows.s ∧
    (data (g x (y - t))).arrows.n = (data (g x y)).arrows.n := by
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have hp := hs (t + 1) (by omega) ht
    have hprev := ih (by omega)
    have hE : Horizontal (g (x + t) y) (g (x + (t + 1 : ℕ)) y) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hg.horizontal (x + t) y
    have hW : Horizontal (g (x - (t + 1 : ℕ)) y) (g (x - t) y) := by
      convert hg.horizontal (x - (t + 1 : ℕ)) y using 1
      congr 2
      omega
    have hS : Vertical (g x (y + t)) (g x (y + (t + 1 : ℕ))) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hg.vertical x (y + t)
    have hN : Vertical (g x (y - (t + 1 : ℕ))) (g x (y - t)) := by
      convert hg.vertical x (y - (t + 1 : ℕ)) using 1
      congr 2
      omega
    exact ⟨(hp.1.east_eq hE).trans hprev.1,
      (hp.2.1.west_eq hW).trans hprev.2.1,
      (hp.2.2.1.south_eq hS).trans hprev.2.2.1,
      (hp.2.2.2.north_eq hN).trans hprev.2.2.2⟩

/-- Boundary-head support is DERIVED at every rank from actual root crosses
and child skeletons. Neither boundary words nor arm stencils are inputs. -/
theorem Skeleton.boundary_heads {g : ℤ → ℤ → Tile} (hg : CardinalPlane g)
    {k : ℕ} {r : Fin 4} {x y : ℤ} (h : Skeleton g k r x y) :
    BoundaryHeads g (radius k) x y := by
  induction k generalizing r x y with
  | zero =>
    have hp := cross_ports (g x y) h.1
    constructor <;> intro t hlo hhi
    all_goals have ht : t = 0 := by simp only [radius] at hlo hhi; omega
    all_goals subst t
    · simpa [radius] using hp.1
    · simpa [radius] using hp.2.1
    · simpa [radius] using hp.2.2.1
    · simpa [radius] using hp.2.2.2.1
  | succ k ih =>
    obtain ⟨hc, _, hnw, hne, hse, hsw⟩ := h
    have qnw := ih hnw
    have qne := ih hne
    have qse := ih hse
    have qsw := ih hsw
    have hs := child_heads_support hg (radius k) x y qnw qne qse qsw
    have hm := axis_edges hg (2 * radius k + 1) x y hs (2 * radius k + 1) (by omega)
    have hp := cross_ports (g x y) hc
    change BoundaryHeads g (2 * radius k + 1) x y
    constructor
    · intro t hlo hhi
      rcases lt_trichotomy t 0 with ht | ht | ht
      · have q := qnw.north (t + (radius k + 1 : ℕ))
          (by omega) (by omega)
        convert q using 1
        congr 6 <;> omega
      · subst t
        simpa [radius] using (congrArg (fun e : Edge => e.2.1) hm.2.2.2).trans hp.1
      · have q := qne.north (t - (radius k + 1 : ℕ))
          (by omega) (by omega)
        convert q using 1
        congr 6 <;> omega
    · intro t hlo hhi
      rcases lt_trichotomy t 0 with ht | ht | ht
      · have q := qne.east (t + (radius k + 1 : ℕ))
          (by omega) (by omega)
        convert q using 1
        congr 6 <;> omega
      · subst t
        simpa [radius] using (congrArg (fun e : Edge => e.2.1) hm.1).trans hp.2.1
      · have q := qse.east (t - (radius k + 1 : ℕ))
          (by omega) (by omega)
        convert q using 1
        congr 6 <;> omega
    · intro t hlo hhi
      rcases lt_trichotomy t 0 with ht | ht | ht
      · have q := qsw.south (t + (radius k + 1 : ℕ))
          (by omega) (by omega)
        convert q using 1
        congr 6 <;> omega
      · subst t
        simpa [radius] using (congrArg (fun e : Edge => e.2.1) hm.2.2.1).trans hp.2.2.1
      · have q := qse.south (t - (radius k + 1 : ℕ))
          (by omega) (by omega)
        convert q using 1
        congr 6 <;> omega
    · intro t hlo hhi
      rcases lt_trichotomy t 0 with ht | ht | ht
      · have q := qnw.west (t + (radius k + 1 : ℕ))
          (by omega) (by omega)
        convert q using 1
        congr 6 <;> omega
      · subst t
        simpa [radius] using (congrArg (fun e : Edge => e.2.1) hm.2.1).trans hp.2.2.2.1
      · have q := qsw.west (t - (radius k + 1 : ℕ))
          (by omega) (by omega)
        convert q using 1
        congr 6 <;> omega

/-- The derived child boundary heads make every noncentral axial tile
transparent, at every rank. -/
theorem Skeleton.axis_support {g : ℤ → ℤ → Tile} (hg : CardinalPlane g)
    {k : ℕ} {r : Fin 4} {x y : ℤ} (h : Skeleton g k r x y)
    (t : ℕ) (ht : 0 < t) (hT : t ≤ radius k) :
    HorizontalThrough (g (x + t) y) ∧ HorizontalThrough (g (x - t) y) ∧
    VerticalThrough (g x (y + t)) ∧ VerticalThrough (g x (y - t)) := by
  cases k with
  | zero => simp only [radius] at hT; omega
  | succ k =>
    obtain ⟨_, _, hnw, hne, hse, hsw⟩ := h
    exact child_heads_support hg (radius k) x y
      (hnw.boundary_heads hg) (hne.boundary_heads hg)
      (hse.boundary_heads hg) (hsw.boundary_heads hg) t ht hT

theorem Skeleton.axis_transmission {g : ℤ → ℤ → Tile} (hg : CardinalPlane g)
    {k : ℕ} {r : Fin 4} {x y : ℤ} (h : Skeleton g k r x y)
    (t : ℕ) (hT : t ≤ radius k) :
    (data (g (x + t) y)).arrows.e = (data (g x y)).arrows.e ∧
    (data (g (x - t) y)).arrows.w = (data (g x y)).arrows.w ∧
    (data (g x (y + t))).arrows.s = (data (g x y)).arrows.s ∧
    (data (g x (y - t))).arrows.n = (data (g x y)).arrows.n :=
  axis_edges hg (radius k) x y (h.axis_support hg) t hT

theorem Skeleton.axis_cross_free {g : ℤ → ℤ → Tile} (hg : CardinalPlane g)
    {k : ℕ} {r : Fin 4} {x y : ℤ} (h : Skeleton g k r x y)
    (t : ℕ) (ht : 0 < t) (hT : t ≤ radius k) :
    ¬ IsCross (g (x + t) y) ∧ ¬ IsCross (g (x - t) y) ∧
    ¬ IsCross (g x (y + t)) ∧ ¬ IsCross (g x (y - t)) := by
  have hs := h.axis_support hg t ht hT
  exact ⟨HorizontalThrough.not_cross _ hs.1, HorizontalThrough.not_cross _ hs.2.1,
    VerticalThrough.not_cross _ hs.2.2.1, VerticalThrough.not_cross _ hs.2.2.2⟩

/-- A skeleton whose radius reaches a positive horizontal period is impossible.
This needs no window injectivity, global parity, or higher-rank counting. -/
theorem Skeleton.excludes_period {g : ℤ → ℤ → Tile} (hg : CardinalPlane g)
    {k : ℕ} {r : Fin 4} {x y : ℤ} (h : Skeleton g k r x y)
    (m : ℕ) (hm : 0 < m) (hR : m ≤ radius k)
    (hperiod : ∀ u v, g (u + m) v = g u v) : False := by
  have hnc := (h.axis_cross_free hg m hm hR).1
  rw [hperiod] at hnc
  exact hnc h.root

theorem self_le_radius (k : ℕ) : k ≤ radius k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [radius]; omega

/-- Conditional endpoint: arbitrary-rank existence is a separate geometric
obligation, proved in RobinsonUnboundedSkeletons, not a valid-tiling field. -/
theorem unbounded_skeletons_exclude_period {g : ℤ → ℤ → Tile} (hg : CardinalPlane g)
    (hs : ∀ k : ℕ, ∃ (r : Fin 4) (x y : ℤ), Skeleton g k r x y)
    (m : ℕ) (hm : 0 < m) (hperiod : ∀ u v, g (u + m) v = g u v) : False := by
  obtain ⟨r, x, y, h⟩ := hs m
  exact h.excludes_period hg m hm (self_le_radius m) hperiod

end CrossSkeleton
end PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles
