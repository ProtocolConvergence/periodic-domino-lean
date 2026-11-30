module

/- A finite commuting causal graph gives a genuine action torus.
This algebraic construction does not assert that physical parent maps commute. -/
public import PeriodicDomino.Internal.ActionTorus

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal

/-- Any function orbit confined to a finite set is eventually periodic.
The period and preperiod come from the pigeonhole repetition of the first
`card S + 1` iterates. -/
theorem finite_orbit_eventually_periodic {α : Type} (f : α → α)
    (S : Finset α) (start : α) (hstart : start ∈ S)
    (hclosed : ∀ a ∈ S, f a ∈ S) :
    ∃ m r : ℕ, 0 < r ∧ ∀ k ≥ m, f^[k + r] start = f^[k] start := by
  classical
  have hiter_mem : ∀ k : ℕ, f^[k] start ∈ S := by
    intro k
    induction k with
    | zero => exact hstart
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact hclosed _ ih
  let count := Fintype.card { a // a ∈ S }
  let orbit : Fin (count + 1) → { a // a ∈ S } := fun k =>
    ⟨f^[k.1] start, hiter_mem k.1⟩
  have hcard : Fintype.card { a // a ∈ S } <
      Fintype.card (Fin (count + 1)) := by
    simp only [Fintype.card_fin, count]
    omega
  obtain ⟨first, second, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt orbit hcard
  rcases first with ⟨fv, hf⟩
  rcases second with ⟨sv, hs⟩
  have hvalueNe : fv ≠ sv := by
    intro hvalue
    apply hne
    exact Fin.ext hvalue
  have heqValue : f^[fv] start = f^[sv] start := congrArg Subtype.val heq
  rcases lt_or_gt_of_ne hvalueNe with hlt | hgt
  · refine ⟨fv, sv - fv, by omega, ?_⟩
    intro k hk
    suffices htail : ∀ j : ℕ, f^[fv + j + (sv - fv)] start = f^[fv + j] start by
      have hjk : k = fv + (k - fv) := by omega
      rw [hjk]
      exact htail (k - fv)
    intro j
    induction j with
    | zero =>
        simp only [Nat.add_zero]
        rw [show fv + (sv - fv) = sv by omega]
        exact heqValue.symm
    | succ j ih =>
        calc f^[fv + (j + 1) + (sv - fv)] start
            = f (f^[fv + j + (sv - fv)] start) := by
                rw [show fv + (j + 1) + (sv - fv) =
                    (fv + j + (sv - fv)) + 1 by omega,
                  Function.iterate_succ_apply']
          _ = f (f^[fv + j] start) := congrArg f ih
          _ = f^[fv + (j + 1)] start := by
                rw [show fv + (j + 1) = (fv + j) + 1 by omega,
                  Function.iterate_succ_apply']
  · refine ⟨sv, fv - sv, by omega, ?_⟩
    intro k hk
    suffices htail : ∀ j : ℕ, f^[sv + j + (fv - sv)] start = f^[sv + j] start by
      have hjk : k = sv + (k - sv) := by omega
      rw [hjk]
      exact htail (k - sv)
    intro j
    induction j with
    | zero =>
        simp only [Nat.add_zero]
        rw [show sv + (fv - sv) = fv by omega]
        exact heqValue
    | succ j ih =>
        calc f^[sv + (j + 1) + (fv - sv)] start
            = f (f^[sv + j + (fv - sv)] start) := by
                rw [show sv + (j + 1) + (fv - sv) =
                    (sv + j + (fv - sv)) + 1 by omega,
                  Function.iterate_succ_apply']
          _ = f (f^[sv + j] start) := congrArg f ih
          _ = f^[sv + (j + 1)] start := by
                rw [show sv + (j + 1) = (sv + j) + 1 by omega,
                  Function.iterate_succ_apply']


/-- Two commuting maps on a nonempty finite set have a common periodic point.
Neither map is required to be injective: first enter a cycle of the left map,
then a cycle of the right map. Commutation preserves the first period. -/
theorem finite_commuting_maps_common_periodic_point {α : Type}
    [Finite α] [Nonempty α] (left right : α → α)
    (hc : Function.Commute left right) :
    ∃ (z : α) (w h : ℕ), 0 < w ∧ 0 < h ∧ left^[w] z = z ∧ right^[h] z = z := by
  classical
  letI := Fintype.ofFinite α
  let seed : α := Classical.choice (inferInstance : Nonempty α)
  obtain ⟨m, w, hw, hl⟩ := finite_orbit_eventually_periodic
    left Finset.univ seed (by simp) (by simp)
  let a := left^[m] seed
  have hla : left^[w] a = a := by
    simpa only [a, ← Function.iterate_add_apply, Nat.add_comm] using hl m (by omega)
  obtain ⟨k, h, hh, hr⟩ := finite_orbit_eventually_periodic
    right Finset.univ a (by simp) (by simp)
  refine ⟨right^[k] a, w, h, hw, hh, ?_, ?_⟩
  · rw [(hc.iterate_iterate w k).eq, hla]
  · simpa only [← Function.iterate_add_apply, Nat.add_comm] using hr k (by omega)

/-- Canonical natural index of a cyclic predecessor, including the zero seam. -/
theorem torusPred_val {n : ℕ} (i : Fin n) :
    (torusPred i).val = if i.val = 0 then n-1 else i.val-1 := by
  have hn : 0 < n := by have := i.isLt; omega
  by_cases hi : i.val = 0
  · rw [if_pos hi]
    have h := torusIndex_add n hn (-1)
    have hx : -1 + (n : ℤ) = ((⟨n-1, by omega⟩ : Fin n).val : ℤ) := by
      dsimp
      omega
    rw [hx, torusIndex_fin] at h
    simpa only [torusPred, hi, Int.natCast_zero, zero_sub] using
      (congrArg Fin.val h).symm
  · rw [if_neg hi]
    have hx : (i.val : ℤ)-1 = ((⟨i.val-1, by omega⟩ : Fin n).val : ℤ) := by
      dsimp
      omega
    change (torusIndex n hn ((i.val : ℤ)-1)).val = i.val-1
    rw [hx]
    exact congrArg Fin.val (torusIndex_fin n hn ⟨i.val-1, by omega⟩)

/-- Enumerate a forward orbit in reverse coordinate order, so a cyclic west
or north step applies the parent map rather than its inverse. -/
def reverseOrbit {α : Type*} (f : α → α) {n : ℕ} (z : α) (i : Fin n) : α :=
  f^[n-1-i.val] z

/-- A periodic point makes the reverse enumeration close at the zero seam. -/
theorem reverseOrbit_pred {α : Type*} (f : α → α) {n : ℕ} (z : α)
    (hz : f^[n] z = z) (i : Fin n) :
    reverseOrbit f z (torusPred i) = f (reverseOrbit f z i) := by
  have hn : 0 < n := by have := i.isLt; omega
  unfold reverseOrbit
  rw [torusPred_val]
  by_cases hi : i.val = 0
  · rw [if_pos hi, Nat.sub_self, Function.iterate_zero_apply, hi, Nat.sub_zero]
    rw [← Function.iterate_succ_apply' f (n-1), show (n-1).succ = n by omega, hz]
  · rw [if_neg hi]
    have he : n-1-(i.val-1) = (n-1-i.val)+1 := by have := i.isLt; omega
    rw [he, Function.iterate_succ_apply']

/-- A common periodic point supplies an explicit finite table of action labels.
The two periods may be unrelated; both wraparound seams use actual actions. -/
def actionTorusOfCommonPeriodicPoint {α : Type*} (ξ : Xi)
    (color : α → Genome) (left right : α → α)
    (hc : Function.Commute left right)
    (ha : ∀ a, (color (left a), color (right a), color a) ∈ ξ)
    (z : α) (w h : ℕ) (hw : 0 < w) (hh : 0 < h)
    (hl : left^[w] z = z) (hr : right^[h] z = z) : ActionTorus ξ where
  width := w
  height := h
  width_pos := hw
  height_pos := hh
  cell i j := color (reverseOrbit left (reverseOrbit right z j) i)
  action i j := by
    have hl' : left^[w] (reverseOrbit right z j) = reverseOrbit right z j := by
      unfold reverseOrbit
      rw [(hc.iterate_iterate w (h-1-j.val)).eq, hl]
    have hright : reverseOrbit left (reverseOrbit right z (torusPred j)) i =
        right (reverseOrbit left (reverseOrbit right z j) i) := by
      rw [reverseOrbit_pred right z hr]
      exact (hc.iterate_left (w-1-i.val)).eq _
    rw [reverseOrbit_pred left _ hl', hright]
    exact ha _

/-- Nonempty finite commuting parent maps with genuine stored action labels
always yield a torus. There is deliberately no injectivity or surjectivity
premise, and no assertion here about arbitrary physical birth graphs. -/
theorem actionTorus_of_finite_commuting_parents {α : Type}
    [Finite α] [Nonempty α] (ξ : Xi) (color : α → Genome) (left right : α → α)
    (hc : Function.Commute left right)
    (ha : ∀ a, (color (left a), color (right a), color a) ∈ ξ) :
    Nonempty (ActionTorus ξ) := by
  obtain ⟨z, w, h, hw, hh, hl, hr⟩ :=
    finite_commuting_maps_common_periodic_point left right hc
  exact ⟨actionTorusOfCommonPeriodicPoint ξ color left right hc ha z w h hw hh hl hr⟩

end PeriodicDomino.Internal
