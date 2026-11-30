module

/- Finite commuting constraint graphs extracted from singly periodic planes.
The period need not be axis aligned or primitive. -/
public import PeriodicDomino.Internal.ActionGraph

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal

/-- A finite grid of labels with commuting west/north maps and both edge rules.
The maps are not required to be bijective. -/
structure FiniteGrid (A : Type) (H V : A → A → Prop) where
  Node : Type
  finite : Fintype Node
  nonempty : Nonempty Node
  west : Node → Node
  north : Node → Node
  commute : Function.Commute west north
  label : Node → A
  horizontal : ∀ n, H (label (west n)) (label n)
  vertical : ∀ n, V (label (north n)) (label n)

attribute [instance] FiniteGrid.finite FiniteGrid.nonempty

/-- Swap the two geometric axes without changing the label alphabet. -/
def FiniteGrid.transpose {A : Type} {H V : A → A → Prop}
    (g : FiniteGrid A V H) : FiniteGrid A H V where
  Node := g.Node
  finite := g.finite
  nonempty := g.nonempty
  west := g.north
  north := g.west
  commute := g.commute.symm
  label := g.label
  horizontal := g.vertical
  vertical := g.horizontal

/-- An infinite path in a finite directed graph contains a positive cycle,
which can be repeated in both integer directions. -/
theorem finite_periodic_path {A : Type} [Fintype A] (R : A → A → Prop)
    (f : ℕ → A) (hf : ∀ k, R (f k) (f (k+1))) :
    ∃ (T : ℕ), 0 < T ∧ ∃ g : ℤ → A,
      (∀ z, g (z+T) = g z) ∧ ∀ z, R (g z) (g (z+1)) := by
  classical
  obtain ⟨a,b,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card A+1) => f k.val) (by simp)
  have hab : a.val ≠ b.val := fun h => hne (Fin.ext h)
  have hrepeated : ∃ start T : ℕ, 0 < T ∧ f (start+T) = f start := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a.val,b.val-a.val,by omega,by rw [Nat.add_sub_of_le (by omega)]; exact heq.symm⟩
    · exact ⟨b.val,a.val-b.val,by omega,by rw [Nat.add_sub_of_le (by omega)]; exact heq⟩
  obtain ⟨start,T,hT,hrepeat⟩ := hrepeated
  let seq (i : Fin T) := f (start+i.val)
  have hedge (i : Fin T) : R (seq (torusPred i)) (seq i) := by
    dsimp only [seq]
    rw [torusPred_val]
    by_cases hi : i.val = 0
    · rw [if_pos hi, hi, Nat.add_zero]
      have h := hf (start+(T-1))
      rw [show start+(T-1)+1 = start+T by omega, hrepeat] at h
      exact h
    · rw [if_neg hi]
      have h := hf (start+(i.val-1))
      rw [show start+(i.val-1)+1 = start+i.val by omega] at h
      exact h
  refine ⟨T,hT,fun z => seq (torusIndex T hT z), ?_, ?_⟩
  · intro z
    simp only [torusIndex_add]
  · intro z
    have h := hedge (torusIndex T hT (z+1))
    simpa only [torusPred_index, add_sub_cancel_right] using h

/-- Normalize an index before adding a displacement, or after: same result. -/
theorem torusIndex_shift (n : ℕ) (hn : 0 < n) (x d : ℤ) :
    torusIndex n hn ((torusIndex n hn x).val+d) = torusIndex n hn (x+d) := by
  rw [torusIndex_cast]
  apply Fin.ext
  change ((x % n+d) % n).toNat = ((x+d) % n).toNat
  simp [Int.add_emod]

/-- Any fixed cyclic translation commutes with cyclic predecessor. -/
theorem torusPred_shift {n : ℕ} (hn : 0 < n) (i : Fin n) (d : ℤ) :
    torusIndex n hn ((torusPred i).val+d) = torusPred (torusIndex n hn (i.val+d)) := by
  change torusIndex n hn ((torusIndex n hn ((i.val : ℤ)-1)).val+d) =
    torusPred (torusIndex n hn (i.val+d))
  rw [torusIndex_shift, torusPred_index]
  congr 1
  ring

/-- A finite-width strip with a skew horizontal seam has a finite commuting
constraint graph. The seam need only match on the nonnegative ray. Finite windows retain enough rows to check the entire skew;
repeating a cycle of overlapping windows introduces a second periodic direction. -/
theorem finiteGrid_of_skew_strip {A : Type} [Fintype A] (H V : A → A → Prop)
    (w : ℕ) (hw : 0 < w) (d : ℤ) (u : Fin w → ℤ → A)
    (hinside : ∀ i : Fin w, i.val ≠ 0 → ∀ y, H (u (torusPred i) y) (u i y))
    (hvertical : ∀ i y, V (u i y) (u i (y+1)))
    (hseam : ∀ y, 0 ≤ y → H (u ⟨w-1,by omega⟩ (y+d)) (u ⟨0,hw⟩ y)) :
    Nonempty (FiniteGrid A H V) := by
  classical
  have hdlo : -(d.natAbs : ℤ) ≤ d := by
    have h : -d ≤ ((-d).natAbs : ℤ) := Int.le_natAbs
    simp only [Int.natAbs_neg] at h
    omega
  have hdhi : d ≤ (d.natAbs : ℤ) := Int.le_natAbs
  let height := 2*d.natAbs+2
  have hheight : 2 ≤ height := by dsimp [height]; omega
  let zero : Fin height := ⟨0,by omega⟩
  let one : Fin height := ⟨1,by omega⟩
  let center : Fin height := ⟨d.natAbs,by dsimp [height]; omega⟩
  have hdnonneg : 0 ≤ (d.natAbs : ℤ)+d := by omega
  have hseamCast := Int.toNat_of_nonneg hdnonneg
  let seam : Fin height := ⟨((d.natAbs : ℤ)+d).toNat,by dsimp [height]; omega⟩
  let Valid (b : Fin w → Fin height → A) : Prop :=
    (∀ i : Fin w, i.val ≠ 0 → H (b (torusPred i) zero) (b i zero)) ∧
    (∀ i, V (b i zero) (b i one)) ∧
    H (b ⟨w-1,by omega⟩ seam) (b ⟨0,hw⟩ center)
  let State := {b : Fin w → Fin height → A // Valid b}
  letI : Fintype State := Fintype.ofFinite State
  let Overlap (a b : State) : Prop := ∀ i (k : Fin (height-1)),
    a.val i ⟨k.val+1,by have := k.isLt; omega⟩ = b.val i ⟨k.val,by have := k.isLt; omega⟩
  have hvalid (n : ℕ) : Valid (fun i j => u i ((n : ℤ)+j.val)) := by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      exact hinside i hi _
    · intro i
      simpa only [zero, one, Nat.cast_zero, Nat.cast_one, add_zero] using hvertical i n
    · have h := hseam ((n : ℤ)+d.natAbs) (by positivity)
      simpa only [seam, center, hseamCast, add_assoc] using h
  let path (n : ℕ) : State := ⟨fun i j => u i ((n : ℤ)+j.val),hvalid n⟩
  have hpath (n : ℕ) : Overlap (path n) (path (n+1)) := by
    intro i k
    dsimp only [path]
    congr 1
    push_cast
    ring
  obtain ⟨T,hT,g,hperiod,hoverlap⟩ := finite_periodic_path Overlap path hpath
  let v (i : Fin w) (z : ℤ) := (g z).val i zero
  have hwindow (k : ℕ) (hk : k < height) (z : ℤ) (i : Fin w) :
      (g z).val i ⟨k,hk⟩ = v i (z+k) := by
    induction k generalizing z with
    | zero => simp only [v, zero, Nat.cast_zero, add_zero]
    | succ k ih =>
      have h := hoverlap z i ⟨k,by omega⟩
      change (g z).val i ⟨k+1,hk⟩ = (g (z+1)).val i ⟨k,by omega⟩ at h
      rw [h, ih (by omega)]
      congr 1
      push_cast
      ring
  have hvperiod (i : Fin w) (z : ℤ) : v i (z+T) = v i z := by
    dsimp only [v]
    rw [hperiod]
  have hvindex (i : Fin w) (z : ℤ) : v i (torusIndex T hT z).val = v i z := by
    rw [torusIndex_cast]
    exact periodic_int_mod (v i) T (hvperiod i) z
  have hvinside (i : Fin w) (hi : i.val ≠ 0) (z : ℤ) :
      H (v (torusPred i) z) (v i z) := (g z).property.1 i hi
  have hvvertical (i : Fin w) (z : ℤ) : V (v i z) (v i (z+1)) := by
    have h := (g z).property.2.1 i
    change V (v i z) ((g z).val i ⟨1,by omega⟩) at h
    simpa only [Nat.cast_one] using (hwindow 1 (by omega) z i) ▸ h
  have hvseam (z : ℤ) : H (v ⟨w-1,by omega⟩ (z+d)) (v ⟨0,hw⟩ z) := by
    have h := (g (z-d.natAbs)).property.2.2
    change H ((g (z-d.natAbs)).val ⟨w-1,by omega⟩ seam)
      ((g (z-d.natAbs)).val ⟨0,hw⟩ center) at h
    rw [hwindow seam.val seam.isLt, hwindow center.val center.isLt] at h
    have he₁ : z-d.natAbs+(seam.val : ℤ) = z+d := by dsimp only [seam]; omega
    have he₂ : z-d.natAbs+(center.val : ℤ) = z := by dsimp only [center]; omega
    rwa [he₁,he₂] at h
  let west (n : Fin w × Fin T) :=
    if n.1.val = 0 then (⟨w-1,by omega⟩,torusIndex T hT ((n.2.val : ℤ)+d))
    else (torusPred n.1,n.2)
  let north (n : Fin w × Fin T) := (n.1,torusPred n.2)
  refine ⟨{
    Node := Fin w × Fin T
    finite := inferInstance
    nonempty := ⟨(⟨0,hw⟩,⟨0,hT⟩)⟩
    west := west
    north := north
    commute := ?_
    label := fun n => v n.1 n.2.val
    horizontal := ?_
    vertical := ?_ }⟩
  · rintro ⟨i,j⟩
    by_cases hi : i.val = 0
    · simp only [west, north, hi, ↓reduceIte]
      exact Prod.ext rfl (torusPred_shift hT j d)
    · simp only [west, north, hi, ↓reduceIte]
  · rintro ⟨i,j⟩
    by_cases hi : i.val = 0
    · have hieq : i = ⟨0,hw⟩ := Fin.ext hi
      simp only [west, hi, ↓reduceIte, hvindex]
      rw [hieq]
      exact hvseam j.val
    · simp only [west, hi, ↓reduceIte]
      exact hvinside i hi j.val
  · rintro ⟨i,j⟩
    change V (v i (torusPred j).val) (v i j.val)
    change V (v i (torusIndex T hT ((j.val : ℤ)-1)).val) (v i j.val)
    rw [hvindex]
    simpa only [sub_add_cancel] using hvvertical i ((j.val : ℤ)-1)

/-- Cut a positive horizontal component of a plane period into a skew strip. -/
theorem finiteGrid_of_positive_period {A : Type} [Fintype A] (H V : A → A → Prop)
    (w : ℕ) (hw : 0 < w) (d : ℤ) (f : ℤ → ℤ → A)
    (hH : ∀ x y, H (f x y) (f (x+1) y))
    (hV : ∀ x y, V (f x y) (f x (y+1)))
    (hp : ∀ x y, f (x+w) (y+d) = f x y) : Nonempty (FiniteGrid A H V) := by
  apply finiteGrid_of_skew_strip H V w hw d (fun i y => f i.val y)
  · intro i hi y
    have he : ((torusPred i).val : ℤ)+1 = i.val := by
      have hv := torusPred_val i
      rw [if_neg hi] at hv
      have := i.isLt
      omega
    simpa only [he] using hH (torusPred i).val y
  · intro i y
    exact hV i.val y
  · intro y _
    have he : f (w : ℤ) (y+d) = f 0 y := by simpa only [zero_add] using hp 0 y
    have h := hH ((w : ℤ)-1) (y+d)
    rw [sub_add_cancel,he] at h
    have hcast : ((w-1 : ℕ) : ℤ) = (w : ℤ)-1 := by omega
    simpa only [hcast, Nat.cast_zero] using h

/-- Reverse a period if necessary so its first component is positive. -/
theorem finiteGrid_of_nonzero_x_period {A : Type} [Fintype A] (H V : A → A → Prop)
    (f : ℤ → ℤ → A) (hH : ∀ x y, H (f x y) (f (x+1) y))
    (hV : ∀ x y, V (f x y) (f x (y+1))) (dx dy : ℤ) (hx : dx ≠ 0)
    (hp : ∀ x y, f (x+dx) (y+dy) = f x y) : Nonempty (FiniteGrid A H V) := by
  by_cases hpos : 0 < dx
  · have hc : (dx.toNat : ℤ) = dx := Int.toNat_of_nonneg (by omega)
    exact finiteGrid_of_positive_period H V dx.toNat (by omega) dy f hH hV
      (by simpa only [hc] using hp)
  · have hc : ((-dx).toNat : ℤ) = -dx := Int.toNat_of_nonneg (by omega)
    apply finiteGrid_of_positive_period H V (-dx).toNat (by omega) (-dy) f hH hV
    intro x y
    rw [hc]
    have h := hp (x-dx) (y-dy)
    rw [sub_add_cancel, sub_add_cancel] at h
    simpa only [sub_eq_add_neg] using h.symm

/-- One arbitrary nonzero period suffices. Transposition handles a zero first
component; finite overlapping strip windows supply the transverse repetition. -/
theorem finiteGrid_of_periodic_plane {A : Type} [Fintype A] (H V : A → A → Prop)
    (f : ℤ → ℤ → A) (hH : ∀ x y, H (f x y) (f (x+1) y))
    (hV : ∀ x y, V (f x y) (f x (y+1))) (dx dy : ℤ) (hne : dx ≠ 0 ∨ dy ≠ 0)
    (hp : ∀ x y, f (x+dx) (y+dy) = f x y) : Nonempty (FiniteGrid A H V) := by
  rcases hne with hx | hy
  · exact finiteGrid_of_nonzero_x_period H V f hH hV dx dy hx hp
  · obtain ⟨g⟩ := finiteGrid_of_nonzero_x_period V H (fun x y => f y x)
      (fun x y => hV y x) (fun x y => hH y x) dy dx hy (fun x y => hp y x)
    exact ⟨g.transpose⟩

end PeriodicDomino.Internal
