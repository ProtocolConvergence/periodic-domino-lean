module

/-
Rank-zero parent grouping on arbitrary positive rectangular tori. Parents are
the IMAGE of bumped crosses, not the set of all clipped crosses. No higher-rank
hierarchy or aperiodicity is assumed. Small-torus aliases are excluded by the
forced child rotations, rather than by a size/injectivity premise.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonRotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

set_option autoImplicit false
open scoped Fin.CommRing

namespace PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles

def Bumped (t : Tile) : Prop := (data t).bump = true

def crossRotation (t : Tile) : Fin 4 := ⟨t.val / 4 % 4, Nat.mod_lt _ (by decide)⟩

def BumpedAt (r : Fin 4) (t : Tile) : Prop :=
  t.val = 4 * r.val + 2 ∨ t.val = 4 * r.val + 3

instance (t : Tile) : Decidable (Bumped t) := inferInstanceAs (Decidable (_ = _))
instance (r : Fin 4) (t : Tile) : Decidable (BumpedAt r t) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem bumped_rotation : ∀ t : Tile, Bumped t → BumpedAt (crossRotation t) t := by decide

theorem bumpedAt_properties : ∀ (r : Fin 4) (t : Tile), BumpedAt r t →
    Bumped t ∧ crossRotation t = r := by decide

def cornerX (r : Fin 4) : Fin 3 := ![0, 2, 2, 0] r
def cornerY (r : Fin 4) : Fin 3 := ![0, 0, 2, 2] r

theorem MacroCross3.corner {g : Fin 3 → Fin 3 → Tile} (h : MacroCross3 g) (r : Fin 4) :
    BumpedAt r (g (cornerX r) (cornerY r)) := by
  fin_cases r
  · simpa [BumpedAt, cornerX, cornerY, Fin.ext_iff] using h.1
  · simpa [BumpedAt, cornerX, cornerY, Fin.ext_iff] using h.2.1
  · simpa [BumpedAt, cornerX, cornerY, Fin.ext_iff] using h.2.2.2.1
  · simpa [BumpedAt, cornerX, cornerY, Fin.ext_iff] using h.2.2.1

theorem macro_cross3_of_kind {g : Fin 3 → Fin 3 → Tile}
    (hi : ∀ x y, (g x y).val < 40) (hg : GeometricPatch3 g) {r : Fin 4}
    (hseed : BumpedAt r (g (cornerX r) (cornerY r))) : MacroCross3 g := by
  fin_cases r
  · apply macro_cross3_nw hi hg
    simpa [BumpedAt, cornerX, cornerY, Fin.ext_iff] using hseed
  · apply macro_cross3_ne hi hg
    simpa [BumpedAt, cornerX, cornerY, Fin.ext_iff] using hseed
  · apply macro_cross3_se hi hg
    simpa [BumpedAt, cornerX, cornerY, Fin.ext_iff] using hseed
  · apply macro_cross3_sw hi hg
    simpa [BumpedAt, cornerX, cornerY, Fin.ext_iff] using hseed

namespace ParentTorus

variable {m n : ℕ} [NeZero m] [NeZero n]

abbrev Position (m n : ℕ) := Fin m × Fin n

/-- The existing matching predicate on a rectangular torus. -/
def Valid (g : Position m n → Tile) : Prop := ∀ p,
  Matches (g p) (g (p + (1, 0))) (g (p + (0, 1))) (g (p + (1, 1)))

/-- Arrow and bump matching only. Parent grouping does not use Kari's diagonal labels. -/
def GeometricValid (g : Position m n → Tile) : Prop := ∀ p,
  GeometricSquare (g p) (g (p + (1, 0))) (g (p + (0, 1))) (g (p + (1, 1)))

/-- r=0,1,2,3 gives southeast, southwest, northwest, northeast respectively. -/
def displacement (r : Fin 4) : Position m n :=
  (1 - (cornerX r).val, 1 - (cornerY r).val)

def parent (g : Position m n → Tile) (p : Position m n) : Position m n :=
  p + displacement (crossRotation (g p))

def child (q : Position m n) (r : Fin 4) : Position m n := q - displacement r

/-- This is deliberately an image predicate, not just 'q is a clipped cross'. -/
def IsParent (g : Position m n → Tile) (q : Position m n) : Prop :=
  ∃ p, Bumped (g p) ∧ parent g p = q

instance (g : Position m n → Tile) (q : Position m n) : Decidable (IsParent g q) :=
  inferInstanceAs (Decidable (∃ p, Bumped (g p) ∧ parent g p = q))

/-- A centered window is allowed to wrap or alias. No injectivity is assumed. -/
def centered (g : Position m n → Tile) (q : Position m n) (x y : Fin 3) : Tile :=
  g (q + ((x.val : Fin m) - 1, (y.val : Fin n) - 1))

@[simp] theorem centered_center (g : Position m n → Tile) (q : Position m n) :
    centered g q 1 1 = g q := by
  change g (q + ((1 : Fin m) - 1, (1 : Fin n) - 1)) = g q
  simp only [sub_self]
  change g (q + 0) = g q
  rw [add_zero]

theorem centered_corner (g : Position m n → Tile) (q : Position m n) (r : Fin 4) :
    centered g q (cornerX r) (cornerY r) = g (child q r) := by
  unfold centered child displacement
  congr 1
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  all_goals abel_nf

theorem Valid.geometric {g : Position m n → Tile} (hg : Valid g) : GeometricValid g := by
  intro p
  have hx := (hg (p - (0, 1))).2.1
  have hy := (hg (p - (1, 0))).1
  have ex : p - (0, 1) + (1, 1) = p + (1, 0) := by ext <;> simp
  have ey : p - (1, 0) + (1, 1) = p + (0, 1) := by ext <;> simp
  rw [ex, sub_add_cancel] at hx
  rw [ey, sub_add_cancel] at hy
  exact ⟨hx, hy, (hg p).2.1, (hg p).1, (hg p).2.2.2⟩

theorem GeometricValid.centered_patch {g : Position m n → Tile} (hg : GeometricValid g) (q : Position m n) :
    GeometricPatch3 (centered g q) := by
  intro x y
  have h := hg (q + ((x.val : Fin m) - 1, (y.val : Fin n) - 1))
  have hx : q + ((x.val : Fin m) - 1, (y.val : Fin n) - 1) + (1, 0) =
      q + (((x.val + 1 : ℕ) : Fin m) - 1, (y.val : Fin n) - 1) := by
    ext <;> simp
    abel_nf
  have hy : q + ((x.val : Fin m) - 1, (y.val : Fin n) - 1) + (0, 1) =
      q + ((x.val : Fin m) - 1, ((y.val + 1 : ℕ) : Fin n) - 1) := by
    ext <;> simp
    abel_nf
  have hd : q + ((x.val : Fin m) - 1, (y.val : Fin n) - 1) + (1, 1) =
      q + (((x.val + 1 : ℕ) : Fin m) - 1, ((y.val + 1 : ℕ) : Fin n) - 1) := by
    ext <;> simp <;> abel_nf
  simpa only [centered, Fin.val_castSucc, Fin.val_succ, hx, hy, hd] using h

theorem Valid.centered_patch {g : Position m n → Tile} (hg : Valid g) (q : Position m n) :
    GeometricPatch3 (centered g q) := hg.geometric.centered_patch q

/-- Membership is witnessed locally by one inward-pointing bumped child. This
algebraic characterization needs no matching, interior, or injectivity premise. -/
theorem isParent_iff_child {g : Position m n → Tile} (q : Position m n) :
    IsParent g q ↔ ∃ r : Fin 4, BumpedAt r (g (child q r)) := by
  constructor
  · rintro ⟨p, hp, hq⟩
    refine ⟨crossRotation (g p), ?_⟩
    have hc : child q (crossRotation (g p)) = p := by
      rw [← hq]
      simp only [child, parent, add_sub_cancel_right]
    rw [hc]
    exact bumped_rotation (g p) hp
  · rintro ⟨r, hr⟩
    obtain ⟨hb, he⟩ := bumpedAt_properties r _ hr
    refine ⟨child q r, hb, ?_⟩
    unfold parent
    rw [he]
    exact sub_add_cancel q (displacement r)

/-- Membership depends only on the four diagonal child sites. Thus two
matching local views cannot disagree on the parent mark. -/
theorem isParent_congr {g h : Position m n → Tile} {q : Position m n}
    (he : ∀ r, g (child q r) = h (child q r)) : IsParent g q ↔ IsParent h q := by
  simp only [isParent_iff_child, he]

/-- Parent-image membership is exactly the centered macro stencil whenever
that local window is interior and geometrically matched. No global hypotheses
are required, so the criterion also applies next to an A₂ boundary. -/
theorem isParent_iff_macro {g : Position m n → Tile} (q : Position m n)
    (hi : ∀ x y, (centered g q x y).val < 40)
    (hg : GeometricPatch3 (centered g q)) :
    IsParent g q ↔ MacroCross3 (centered g q) := by
  rw [isParent_iff_child]
  constructor
  · rintro ⟨r, hr⟩
    apply macro_cross3_of_kind hi hg (r := r)
    simpa only [centered_corner] using hr
  · intro hm
    exact ⟨0, by simpa only [centered_corner] using hm.corner 0⟩

/-- Any of the four corners decides membership, not merely the existence of
some clipped cross. This makes markings independent of the chosen child. -/
theorem isParent_iff_corner {g : Position m n → Tile} (q : Position m n)
    (hi : ∀ x y, (centered g q x y).val < 40)
    (hg : GeometricPatch3 (centered g q)) (r : Fin 4) :
    IsParent g q ↔ BumpedAt r (g (child q r)) := by
  constructor
  · intro hp
    simpa only [centered_corner] using ((isParent_iff_macro q hi hg).mp hp).corner r
  · intro hr
    exact (isParent_iff_child q).mpr ⟨r, hr⟩

/-- All four seed orientations select the same centered local grouping. -/
theorem parent_macro {g : Position m n → Tile} (hi : ∀ p, (g p).val < 40)
    (hg : GeometricValid g) {p : Position m n} (hp : Bumped (g p)) :
    MacroCross3 (centered g (parent g p)) := by
  apply macro_cross3_of_kind (g := centered g (parent g p)) (r := crossRotation (g p))
    (fun x y => hi _) (hg.centered_patch _)
  rw [centered_corner]
  change BumpedAt (crossRotation (g p)) (g (p + displacement (crossRotation (g p)) -
    displacement (crossRotation (g p))))
  simpa only [add_sub_cancel_right] using bumped_rotation (g p) hp

theorem parent_clipped {g : Position m n → Tile} (hi : ∀ p, (g p).val < 40)
    (hg : GeometricValid g) {q : Position m n} (hq : IsParent g q) :
    IsCross (g q) ∧ (data (g q)).bump = false := by
  obtain ⟨p, hp, rfl⟩ := hq
  obtain ⟨r, axis, he, _⟩ := (parent_macro hi hg hp).2.2.2.2
  have he' : g (parent g p) = clippedCross r axis := by simpa only [centered_center] using he
  rw [he']
  exact clippedCross_properties r axis

/-- Every parent image has a child of each of the four DISTINCT rotation classes. -/
theorem parent_children {g : Position m n → Tile} (hi : ∀ p, (g p).val < 40)
    (hg : GeometricValid g) {q : Position m n} (hq : IsParent g q) (r : Fin 4) :
    BumpedAt r (g (child q r)) := by
  obtain ⟨p, hp, rfl⟩ := hq
  simpa only [centered_corner] using (parent_macro hi hg hp).corner r

/-- Aliased coordinates would give one tile two different rotations. -/
theorem children_injective {g : Position m n → Tile} (hi : ∀ p, (g p).val < 40)
    (hg : GeometricValid g) {q : Position m n} (hq : IsParent g q) : Function.Injective (child q) := by
  intro r s h
  have hr := (bumpedAt_properties r _ (parent_children hi hg hq r)).2
  have hs := (bumpedAt_properties s _ (parent_children hi hg hq s)).2
  rw [h] at hr
  exact hr.symm.trans hs

theorem child_parent {g : Position m n → Tile} (hi : ∀ p, (g p).val < 40)
    (hg : GeometricValid g) {q : Position m n} (hq : IsParent g q) (r : Fin 4) :
    parent g (child q r) = q := by
  have hr := (bumpedAt_properties r _ (parent_children hi hg hq r)).2
  change child q r + displacement (crossRotation (g (child q r))) = q
  rw [hr]
  exact sub_add_cancel q (displacement r)

/-- Exact fiber description: there are no additional, non-diagonal children. -/
theorem parent_fiber_iff {g : Position m n → Tile} (hi : ∀ p, (g p).val < 40)
    (hg : GeometricValid g) {q : Position m n} (hq : IsParent g q) (p : Position m n) :
    (Bumped (g p) ∧ parent g p = q) ↔ ∃ r : Fin 4, p = child q r := by
  constructor
  · rintro ⟨_, hp⟩
    refine ⟨crossRotation (g p), ?_⟩
    simp only [child, ← hp, parent, add_sub_cancel_right]
  · rintro ⟨r, rfl⟩
    exact ⟨(bumpedAt_properties r _ (parent_children hi hg hq r)).1, child_parent hi hg hq r⟩

/-- The domain, image, and exact fibers of the rank-zero parent map. -/
abbrev Bumps (g : Position m n → Tile) := {p // Bumped (g p)}
abbrev Parents (g : Position m n → Tile) := {q // IsParent g q}
abbrev Fiber (g : Position m n → Tile) (q : Position m n) :=
  {p // Bumped (g p) ∧ parent g p = q}

/-- Rotation identifies the exact fiber with four labels, including inverse laws. -/
def fiberEquiv {g : Position m n → Tile} (hi : ∀ p, (g p).val < 40)
    (hg : GeometricValid g) {q : Position m n} (hq : IsParent g q) : Fiber g q ≃ Fin 4 where
  toFun p := crossRotation (g p.val)
  invFun r := ⟨child q r, (bumpedAt_properties r _ (parent_children hi hg hq r)).1,
    child_parent hi hg hq r⟩
  left_inv p := by
    apply Subtype.ext
    change child q (crossRotation (g p.val)) = p.val
    calc
      child q (crossRotation (g p.val)) =
          child (parent g p.val) (crossRotation (g p.val)) :=
        congrArg (fun q => child q (crossRotation (g p.val))) p.property.2.symm
      _ = p.val := by simp only [child, parent, add_sub_cancel_right]
  right_inv r := (bumpedAt_properties r _ (parent_children hi hg hq r)).2

theorem fiber_card {g : Position m n → Tile} (hi : ∀ p, (g p).val < 40)
    (hg : GeometricValid g) {q : Position m n} (hq : IsParent g q) : Nat.card (Fiber g q) = 4 := by
  simpa using Nat.card_congr (fiberEquiv hi hg hq)

/-- A bump is exactly a parent-image point together with its child rotation. -/
def parentEquiv {g : Position m n → Tile} (hi : ∀ p, (g p).val < 40)
    (hg : GeometricValid g) : Bumps g ≃ Parents g × Fin 4 where
  toFun p := (⟨parent g p.val, p.val, p.property, rfl⟩, crossRotation (g p.val))
  invFun qr := ⟨child qr.1.val qr.2,
    (bumpedAt_properties qr.2 _ (parent_children hi hg qr.1.property qr.2)).1⟩
  left_inv p := by
    apply Subtype.ext
    change child (parent g p.val) (crossRotation (g p.val)) = p.val
    simp only [child, parent, add_sub_cancel_right]
  right_inv qr := by
    apply Prod.ext
    · apply Subtype.ext
      exact child_parent hi hg qr.1.property qr.2
    · exact (bumpedAt_properties qr.2 _ (parent_children hi hg qr.1.property qr.2)).2

/-- One proved rank reduction, not an assumed all-rank hierarchy. -/
theorem four_to_one {g : Position m n → Tile} (hi : ∀ p, (g p).val < 40)
    (hg : GeometricValid g) : Nat.card (Bumps g) = 4 * Nat.card (Parents g) := by
  simpa only [Nat.card_prod, Nat.card_fin, Nat.mul_comm] using Nat.card_congr (parentEquiv hi hg)

/-- Exact-one coverage on any positive torus supplies a bump. -/
theorem GeometricValid.bump_exists {g : Position m n → Tile} (hg : GeometricValid g) : ∃ p, Bumped (g p) := by
  by_contra h
  push Not at h
  have hf : ∀ p, (data (g p)).bump = false := by
    intro p
    cases he : (data (g p)).bump with
    | false => rfl
    | true => exact False.elim (h p he)
  have hs := (hg 0).2.2.2.2
  simp only [hf, Bool.toNat_false, Nat.add_zero] at hs
  omega

theorem parents_nonempty {g : Position m n → Tile} (hg : GeometricValid g) : Nonempty (Parents g) := by
  obtain ⟨p, hp⟩ := hg.bump_exists
  exact ⟨⟨parent g p, p, hp, rfl⟩⟩

theorem parent_card_pos {g : Position m n → Tile} (hg : GeometricValid g) : 0 < Nat.card (Parents g) := by
  letI : Nonempty (Parents g) := parents_nonempty hg
  exact Nat.card_pos

omit [NeZero m] [NeZero n] in
private theorem bump_sum (g : Position m n → Tile) :
    (∑ p, (data (g p)).bump.toNat) = Nat.card (Bumps g) := by
  have hb : ∀ p, (data (g p)).bump.toNat = if Bumped (g p) then 1 else 0 := by
    intro p
    cases he : (data (g p)).bump <;> simp [Bumped, he]
  simp_rw [hb]
  simp only [Finset.sum_boole, Nat.card_eq_fintype_card, Bumps, Fintype.card_subtype,
    Nat.cast_id]

private theorem bump_sum_translate (g : Position m n → Tile) (d : Position m n) :
    (∑ p, (data (g (p + d))).bump.toNat) = ∑ p, (data (g p)).bump.toNat :=
  Equiv.sum_comp (Equiv.addRight d) (fun p => (data (g p)).bump.toNat)

/-- Coverage is summed WITH multiplicity. Aliased corners are not deduplicated. -/
theorem area_eq_four_bumps {g : Position m n → Tile} (hg : GeometricValid g) :
    m * n = 4 * Nat.card (Bumps g) := by
  have hs : (∑ p : Position m n,
      ((data (g p)).bump.toNat + (data (g (p + (1, 0)))).bump.toNat +
        (data (g (p + (0, 1)))).bump.toNat + (data (g (p + (1, 1)))).bump.toNat)) =
      ∑ _p : Position m n, 1 :=
    Finset.sum_congr rfl (fun p _ => (hg p).2.2.2.2)
  simp only [Finset.sum_add_distrib, bump_sum_translate, bump_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_one] at hs
  omega

/-- The first two factors of four are proved; this is not all-rank divisibility. -/
theorem area_eq_sixteen_parents {g : Position m n → Tile} (hi : ∀ p, (g p).val < 40)
    (hg : GeometricValid g) : m * n = 16 * Nat.card (Parents g) := by
  rw [area_eq_four_bumps hg, four_to_one hi hg]
  ring

theorem sixteen_dvd_area {g : Position m n → Tile} (hi : ∀ p, (g p).val < 40)
    (hg : GeometricValid g) : 16 ∣ m * n :=
  ⟨Nat.card (Parents g), area_eq_sixteen_parents hi hg⟩

end ParentTorus
end PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles
