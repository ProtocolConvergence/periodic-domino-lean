module

/-
The first higher-scale inward corner: a rotation-zero rank-one macro-cross
forces a clipped cross two steps southeast. Actual adjacent arm corridors are
used; the parent set is not assumed to satisfy a new protrusion rule.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonRotation

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles

/-- Complete geometric matching in a finite square, without wraparound. -/
def GeometricPatch {n : ℕ} (g : Fin (n + 1) → Fin (n + 1) → Tile) : Prop := ∀ x y : Fin n,
  GeometricSquare (g x.castSucc y.castSucc) (g x.succ y.castSucc)
    (g x.castSucc y.succ) (g x.succ y.succ)

theorem GeometricPatch.horizontal {n : ℕ} [NeZero n]
    {g : Fin (n + 1) → Fin (n + 1) → Tile} (hg : GeometricPatch g)
    (x : Fin n) (y : Fin (n + 1)) : Horizontal (g x.castSucc y) (g x.succ y) := by
  cases y using Fin.cases with
  | zero => exact (hg x 0).1
  | succ y => exact (hg x y).2.2.1

theorem GeometricPatch.vertical {n : ℕ} [NeZero n]
    {g : Fin (n + 1) → Fin (n + 1) → Tile} (hg : GeometricPatch g)
    (x : Fin (n + 1)) (y : Fin n) : Vertical (g x y.castSucc) (g x y.succ) := by
  cases x using Fin.cases with
  | zero => exact (hg 0 y).2.1
  | succ x => exact (hg x y).2.2.2.1

def subpatch {n k : ℕ} (g : Fin (n + 1) → Fin (n + 1) → Tile)
    (ox oy : ℕ) (hx : ox + k ≤ n) (hy : oy + k ≤ n)
    (x y : Fin (k + 1)) : Tile :=
  g ⟨ox + x.val, by omega⟩ ⟨oy + y.val, by omega⟩

theorem GeometricPatch.restrict {n k : ℕ} {g : Fin (n + 1) → Fin (n + 1) → Tile}
    (hg : GeometricPatch g) (ox oy : ℕ) (hx : ox + k ≤ n) (hy : oy + k ≤ n) :
    GeometricPatch (subpatch g ox oy hx hy) := by
  intro x y
  let u : Fin n := ⟨ox + x.val, by omega⟩
  let v : Fin n := ⟨oy + y.val, by omega⟩
  simpa only [subpatch, u, v, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ, Nat.add_assoc] using hg u v

def northwest3 (g : Fin 4 → Fin 4 → Tile) (x y : Fin 3) : Tile := g x.castSucc y.castSucc

theorem GeometricPatch.northwest3 {g : Fin 4 → Fin 4 → Tile} (hg : GeometricPatch g) :
    GeometricPatch3 (northwest3 g) := by
  intro x y
  exact hg x.castSucc y.castSucc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The east side of a rank-one rotation-zero group forces the bottom of its
adjacent strip to be an upward principal arm. Auxiliary ports are retained. -/
theorem east_strip_tail : ∀ a : Tile, a.val < 40 → Horizontal 6 a →
    ∀ b : Tile, b.val < 40 → Horizontal 26 b → Vertical a b →
    ∀ c : Tile, c.val < 40 → Horizontal 10 c → Vertical b c →
    c = 16 ∨ c = 17 ∨ c = 18 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The south side forces a leftward principal arm at the strip's eastern end. -/
theorem south_strip_tail : ∀ a : Tile, a.val < 40 → Vertical 14 a →
    ∀ b : Tile, b.val < 40 → Vertical 33 b → Horizontal a b →
    ∀ c : Tile, c.val < 40 → Vertical 10 c → Horizontal b c →
    c = 34 ∨ c = 35 ∨ c = 36 := by decide

set_option maxRecDepth 8192 in
private theorem strip_corner_cross : ∀ a : Tile, (a = 16 ∨ a = 17 ∨ a = 18) →
    ∀ b : Tile, (b = 34 ∨ b = 35 ∨ b = 36) →
    ∀ c : Tile, c.val < 40 → Vertical a c → Horizontal b c → IsCross c := by decide

private theorem clipped_zero_rotation : ∀ (r : Fin 4) (axis : Fin 2),
    (clippedCross r axis = 0 ∨ clippedCross r axis = 1) → r = 0 := by decide

private theorem clipped_of_unbumped_cross : ∀ t : Tile,
    IsCross t → (data t).bump = false → ∃ (r : Fin 4) (axis : Fin 2), t = clippedCross r axis := by decide

/-- A genuine first-parent group of rotation zero forces its next inward center.
This does not yet assert the other three rank-one siblings or an all-rank rule. -/
theorem inward_rank_one {g : Fin 4 → Fin 4 → Tile}
    (hi : ∀ x y, (g x y).val < 40) (hg : GeometricPatch g)
    (hm : MacroCross3 (northwest3 g)) (hzero : g 1 1 = 0 ∨ g 1 1 = 1) :
    (g 3 2 = 16 ∨ g 3 2 = 17 ∨ g 3 2 = 18) ∧
    (g 2 3 = 34 ∨ g 2 3 = 35 ∨ g 2 3 = 36) ∧
    ∃ (r : Fin 4) (axis : Fin 2), g 3 3 = clippedCross r axis := by
  obtain ⟨_, hne, hsw, hse, r, axis, he, _, _, hf, hh⟩ := hm
  change g 1 1 = clippedCross r axis at he
  have hr : r = 0 := clipped_zero_rotation r axis (he ▸ hzero)
  subst r
  change g 2 1 = 26 at hf
  change g 1 2 = 33 at hh
  change g 2 0 = 6 ∨ g 2 0 = 7 at hne
  change g 0 2 = 14 ∨ g 0 2 = 15 at hsw
  change g 2 2 = 10 ∨ g 2 2 = 11 at hse
  have e0 : Horizontal 6 (g 3 0) := by
    have h : Horizontal (g 2 0) (g 3 0) := (hg 2 0).1
    rcases hne with hne | hne <;> rw [hne] at h <;> exact h
  have e1 : Horizontal 26 (g 3 1) := by
    have h : Horizontal (g 2 1) (g 3 1) := (hg 2 1).1
    rwa [hf] at h
  have e2 : Horizontal 10 (g 3 2) := by
    have h : Horizontal (g 2 2) (g 3 2) := (hg 2 1).2.2.1
    rcases hse with hse | hse <;> rw [hse] at h <;> exact h
  have east := east_strip_tail (g 3 0) (hi 3 0) e0 (g 3 1) (hi 3 1) e1
    (hg 2 0).2.2.2.1 (g 3 2) (hi 3 2) e2 (hg 2 1).2.2.2.1
  have s0 : Vertical 14 (g 0 3) := by
    have h : Vertical (g 0 2) (g 0 3) := (hg 0 2).2.1
    rcases hsw with hsw | hsw <;> rw [hsw] at h <;> exact h
  have s1 : Vertical 33 (g 1 3) := by
    have h : Vertical (g 1 2) (g 1 3) := (hg 1 2).2.1
    rwa [hh] at h
  have s2 : Vertical 10 (g 2 3) := by
    have h : Vertical (g 2 2) (g 2 3) := (hg 1 2).2.2.2.1
    rcases hse with hse | hse <;> rw [hse] at h <;> exact h
  have south := south_strip_tail (g 0 3) (hi 0 3) s0 (g 1 3) (hi 1 3) s1
    (hg 0 2).2.2.1 (g 2 3) (hi 2 3) s2 (hg 1 2).2.2.1
  have hc := strip_corner_cross (g 3 2) east (g 2 3) south (g 3 3) (hi 3 3)
    (hg 2 2).2.2.2.1 (hg 2 2).2.2.1
  have hb : (data (g 2 2)).bump = true := by
    rcases hse with hse | hse <;> rw [hse] <;> rfl
  have hn : (data (g 3 3)).bump = false := by
    have hq : GeometricSquare (g 2 2) (g 3 2) (g 2 3) (g 3 3) := hg 2 2
    have hs := hq.2.2.2.2
    rw [hb] at hs
    cases hd : (data (g 3 3)).bump with
    | false => rfl
    | true => simp only [hd, Bool.toNat_true] at hs; omega
  exact ⟨east, south, clipped_of_unbumped_cross (g 3 3) hc hn⟩

/-- The original protruding seed and its clipped parent suffice; no macro
certificate needs to be supplied by the caller. -/
theorem inward_rank_one_of_seed {g : Fin 4 → Fin 4 → Tile}
    (hi : ∀ x y, (g x y).val < 40) (hg : GeometricPatch g)
    (hseed : g 0 0 = 2 ∨ g 0 0 = 3) (hzero : g 1 1 = 0 ∨ g 1 1 = 1) :
    ∃ (r : Fin 4) (axis : Fin 2), g 3 3 = clippedCross r axis := by
  have hm := macro_cross3_nw (g := northwest3 g) (fun x y => hi _ _) hg.northwest3 hseed
  exact (inward_rank_one hi hg hm hzero).2.2

end PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles
