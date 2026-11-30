module

/-
All-rank boundary realization for actual recursive cross skeletons. The four
child frames derive the full midpoint edge by supported axis transmission;
recursive boundary words are conclusions, not skeleton fields.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonCrossSkeleton
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonStripRealization

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles.CrossSkeleton
open StripTransfer

/-- A physical finite line, sampled in increasing integer coordinate order. -/
def line {α : Type} (f : ℤ → α) (start : ℤ) (n : ℕ) : List α :=
  (List.range n).map (fun (i : ℕ) => f (start + (i : ℤ)))

theorem line_append {α : Type} (f : ℤ → α) (start : ℤ) (n m : ℕ) :
    line f start (n + m) = line f start n ++ line f (start + n) m := by
  simp only [line, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, Nat.cast_add, add_assoc]

theorem line_eq_ofFn {α : Type} (f : ℤ → α) (start : ℤ) (n : ℕ) :
    line f start n = List.ofFn (fun i : Fin n => f (start + (i.val : ℤ))) := by
  apply List.ext_getElem <;> simp [line]

@[simp] theorem line_one {α : Type} (f : ℤ → α) (start : ℤ) : line f start 1 = [f start] := by
  simp [line]

def eastLine (g : ℤ → ℤ → Tile) (k : ℕ) (x y : ℤ) : List Edge :=
  line (fun t => (data (g (x + radius k) t)).arrows.e)
    (y - radius k) (2 * radius k + 1)

def southLine (g : ℤ → ℤ → Tile) (k : ℕ) (x y : ℤ) : List Edge :=
  line (fun t => (data (g t (y + radius k))).arrows.s)
    (x - radius k) (2 * radius k + 1)

/-- The two child sides and the single central site partition the physical
boundary exactly. No matching assumption is needed for this coordinate lemma. -/
theorem eastLine_split (g : ℤ → ℤ → Tile) (k : ℕ) (x y : ℤ) :
    eastLine g (k + 1) x y =
      eastLine g k (x + (radius k + 1 : ℕ)) (y - (radius k + 1 : ℕ)) ++
      [(data (g (x + radius (k + 1)) y)).arrows.e] ++
      eastLine g k (x + (radius k + 1 : ℕ)) (y + (radius k + 1 : ℕ)) := by
  unfold eastLine
  simp only [radius]
  rw [show 2 * (2 * radius k + 1) + 1 = (2 * radius k + 1) + 1 + (2 * radius k + 1) by omega]
  rw [line_append, line_append, line_one]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  ring_nf

theorem southLine_split (g : ℤ → ℤ → Tile) (k : ℕ) (x y : ℤ) :
    southLine g (k + 1) x y =
      southLine g k (x - (radius k + 1 : ℕ)) (y + (radius k + 1 : ℕ)) ++
      [(data (g x (y + radius (k + 1)))).arrows.s] ++
      southLine g k (x + (radius k + 1 : ℕ)) (y + (radius k + 1 : ℕ)) := by
  unfold southLine
  simp only [radius]
  rw [show 2 * (2 * radius k + 1) + 1 = (2 * radius k + 1) + 1 + (2 * radius k + 1) by omega]
  rw [line_append, line_append, line_one]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  ring_nf

private theorem cross_rotation_arrows : ∀ (t : Tile) (r : Fin 4), IsCross t → crossRotation t = r →
    (data t).arrows = (data (clippedCross r 0)).arrows := by decide

/-- The outward edge of the macro arm is the root cross's complete outward
edge. This does not assert equality of tile IDs or their other edges. -/
theorem macro_outward_edges : ∀ r : Fin 4,
    (data (macroNorth r)).arrows.n = (data (clippedCross r 0)).arrows.n ∧
    (data (macroEast r)).arrows.e = (data (clippedCross r 0)).arrows.e ∧
    (data (macroSouth r)).arrows.s = (data (clippedCross r 0)).arrows.s ∧
    (data (macroWest r)).arrows.w = (data (clippedCross r 0)).arrows.w := by decide

theorem Skeleton.root_arrows {g : ℤ → ℤ → Tile} {k : ℕ} {r : Fin 4} {x y : ℤ}
    (h : Skeleton g k r x y) : (data (g x y)).arrows = (data (clippedCross r 0)).arrows := by
  cases k with
  | zero => exact cross_rotation_arrows _ _ h.1 h.2
  | succ k => exact cross_rotation_arrows _ _ h.1 h.2.1

/-- Both recursive boundary words are derived at EVERY rank from the actual
cross skeleton and cardinal matching. No arm, boundary or transmission
certificate is part of the input skeleton. -/
theorem Skeleton.boundaries {g : ℤ → ℤ → Tile} (hg : CardinalPlane g)
    {k : ℕ} {r : Fin 4} {x y : ℤ} (h : Skeleton g k r x y) :
    eastLine g k x y = (eastWord k r).map (fun t => (data t).arrows.e) ∧
    southLine g k x y = (southWord k r).map (fun t => (data t).arrows.s) := by
  induction k generalizing r x y with
  | zero => simp [eastLine, southLine, radius, line, eastWord, southWord, h.root_arrows]
  | succ k ih =>
    have hm := h.axis_transmission hg (radius (k + 1)) (by omega)
    have hE : (data (g (x + radius (k + 1)) y)).arrows.e = (data (macroEast r)).arrows.e := by
      rw [hm.1, h.root_arrows, (macro_outward_edges r).2.1]
    have hS : (data (g x (y + radius (k + 1)))).arrows.s = (data (macroSouth r)).arrows.s := by
      rw [hm.2.2.1, h.root_arrows, (macro_outward_edges r).2.2.1]
    obtain ⟨_, _, _, hne, hse, hsw⟩ := h
    constructor
    · rw [eastLine_split, (ih hne).1, (ih hse).1, hE]
      simp only [eastWord, List.map_append, List.map_cons, List.map_nil]
    · rw [southLine_split, (ih hsw).2, (ih hse).2, hS]
      simp only [southWord, List.map_append, List.map_cons, List.map_nil]

/-- An actual adjacent interior strip realizes the derived east boundary
relation. Its boundary signatures are proved from the skeleton, not supplied. -/
theorem Skeleton.east_strip {g : ℤ → ℤ → Tile} (hg : CardinalPlane g)
    {k : ℕ} {r : Fin 4} {x y : ℤ} (h : Skeleton g k r x y)
    (hi : ∀ i : Fin (2 * radius k + 1),
      (g (x + radius k + 1) (y - radius k + i.val)).val < 40) :
    Transfer Horizontal Vertical (eastWord k r)
      (g (x + radius k + 1) (y - radius k))
      (g (x + radius k + 1) (y + radius k)) := by
  let b (i : Fin (2 * radius k + 1)) := g (x + radius k) (y - radius k + i.val)
  let f (i : Fin (2 * radius k + 1)) := g (x + radius k + 1) (y - radius k + i.val)
  have ht := transfer_ofFn Horizontal Vertical b f hi
    (fun i => hg.horizontal (x + radius k) (y - radius k + i.val))
    (fun i => by simpa [f, Nat.cast_add, add_assoc] using
      hg.vertical (x + radius k + 1) (y - radius k + i.val))
  have heq : (List.ofFn b).map (fun t => (data t).arrows.e) =
      (eastWord k r).map (fun t => (data t).arrows.e) := by
    rw [← (h.boundaries hg).1]
    simp only [eastLine, line_eq_ofFn, List.map_ofFn, b, Function.comp_def]
  have hs := (east_transfer_congr _ _ heq _ _).mp ht
  convert hs using 1
  · simp [f]
  · dsimp [f]
    congr 1
    omega

theorem Skeleton.south_strip {g : ℤ → ℤ → Tile} (hg : CardinalPlane g)
    {k : ℕ} {r : Fin 4} {x y : ℤ} (h : Skeleton g k r x y)
    (hi : ∀ i : Fin (2 * radius k + 1),
      (g (x - radius k + i.val) (y + radius k + 1)).val < 40) :
    Transfer Vertical Horizontal (southWord k r)
      (g (x - radius k) (y + radius k + 1))
      (g (x + radius k) (y + radius k + 1)) := by
  let b (i : Fin (2 * radius k + 1)) := g (x - radius k + i.val) (y + radius k)
  let f (i : Fin (2 * radius k + 1)) := g (x - radius k + i.val) (y + radius k + 1)
  have ht := transfer_ofFn Vertical Horizontal b f hi
    (fun i => hg.vertical (x - radius k + i.val) (y + radius k))
    (fun i => by simpa [f, Nat.cast_add, add_assoc] using
      hg.horizontal (x - radius k + i.val) (y + radius k + 1))
  have heq : (List.ofFn b).map (fun t => (data t).arrows.s) =
      (southWord k r).map (fun t => (data t).arrows.s) := by
    rw [← (h.boundaries hg).2]
    simp only [southLine, line_eq_ofFn, List.map_ofFn, b, Function.comp_def]
  have hs := (south_transfer_congr _ _ heq _ _).mp ht
  convert hs using 1
  · simp [f]
  · dsimp [f]
    congr 1
    omega

private theorem strip_corner_cross : ∀ a : Tile, (a = 16 ∨ a = 17 ∨ a = 18) →
    ∀ b : Tile, (b = 34 ∨ b = 35 ∨ b = 36) →
    ∀ c : Tile, c.val < 40 → Vertical a c → Horizontal b c → IsCross c := by decide

/-- At every positive rank, the actual rotation-zero skeleton forces its
next inward root cross. The three sibling skeletons are NOT supplied here. -/
theorem Skeleton.inward_cross {g : ℤ → ℤ → Tile} (hg : CardinalPlane g)
    (hi : ∀ u v, (g u v).val < 40)
    {k : ℕ} {x y : ℤ} (h : Skeleton g (k + 1) 0 x y) :
    IsCross (g (x + radius (k + 1) + 1) (y + radius (k + 1) + 1)) := by
  have he := east_tail k (h.east_strip hg (fun i => hi _ _))
  have hs := south_tail k (h.south_strip hg (fun i => hi _ _))
  exact strip_corner_cross _ he _ hs _ (hi _ _)
    (hg.vertical (x + radius (k + 1) + 1) (y + radius (k + 1)))
    (hg.horizontal (x + radius (k + 1)) (y + radius (k + 1) + 1))

end PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles.CrossSkeleton
