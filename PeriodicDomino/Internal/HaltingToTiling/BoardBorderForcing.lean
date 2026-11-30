module

/-
Finite-torus geometry of the actual B border tiles. This excludes an entirely
cornerless border system. BoardSquareForcing supplies full square closure;
the separate A₁ aperiodicity proof is still required for the reduction.
-/
public import PeriodicDomino.Internal.HaltingToTiling.BoardBorderTiles

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.BoardBorderTiles

/-- On a finite permutation orbit, a forward-closed set is backward-closed. -/
theorem finite_closed_reverse {α : Type} [Finite α] {f : α → α}
    (hi : Function.Injective f) {P : α → Prop} (hs : ∀ x, P x → P (f x)) :
    ∀ x, P (f x) → P x := by
  let g : {x // P x} → {x // P x} := fun x => ⟨f x.val, hs x.val x.property⟩
  have hg : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    exact hi (congrArg Subtype.val h)
  intro x hx
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hg ⟨f x, hx⟩
  have he : y.val = x := hi (congrArg Subtype.val hy)
  exact he ▸ y.property

theorem finite_closed_forward {α : Type} [Finite α] {f : α → α}
    (hi : Function.Injective f) {P : α → Prop} (hs : ∀ x, P (f x) → P x) :
    ∀ x, P x → P (f x) := by
  have hn : ∀ x, ¬ P x → ¬ P (f x) := fun x hx hfx => hx (hs x hfx)
  have hr := finite_closed_reverse hi hn
  intro x hx
  by_contra hh
  exact hr x hh hx

theorem fin_forward_all {n : ℕ} [NeZero n] {P : Fin n → Prop}
    (hs : ∀ x, P x → P (x + 1)) {x : Fin n} (hx : P x) : ∀ y, P y := by
  have hi : Function.Injective (fun x : Fin n => x + 1) := by
    intro a b h
    exact add_right_cancel h
  have hr := finite_closed_reverse hi hs
  cases n with
  | zero => exact (Fin.elim0 x)
  | succ n =>
    have hadd (i : Fin n) : i.castSucc + 1 = i.succ := by
      apply Fin.ext
      exact Fin.val_add_one_of_lt (i := i.castSucc) i.isLt
    have hz : ∀ i : Fin (n + 1), P i → P 0 := by
      intro i
      induction i using Fin.induction with
      | zero => exact id
      | succ i ih =>
        intro hp
        apply ih
        apply hr i.castSucc
        rwa [hadd]
    intro y
    induction y using Fin.induction with
    | zero => exact hz x hx
    | succ i ih => simpa only [hadd] using hs i.castSucc ih

variable {m n : ℕ} [NeZero m] [NeZero n]

private theorem diagonal_injective :
    Function.Injective (fun p : Fin m × Fin n => (p.1 + 1, p.2 + 1)) := by
  intro a b h
  exact Prod.ext (add_right_cancel (congrArg Prod.fst h))
    (add_right_cancel (congrArg Prod.snd h))

/-- Without corners, any horizontal border fills a complete torus row. -/
theorem hline_row {g : Fin m → Fin n → Tile} (hg : Toroidal g)
    (hc : ∀ x y, ¬ Corner (g x y)) {x : Fin m} {y : Fin n} (h : HLine (g x y)) :
    ∀ z, HLine (g z y) :=
  fin_forward_all (fun z hz => hline_next _ _ hz (hg z y).1 (hc _ _)) h

theorem vline_column {g : Fin m → Fin n → Tile} (hg : Toroidal g)
    (hc : ∀ x y, ¬ Corner (g x y)) {x : Fin m} {y : Fin n} (h : VLine (g x y)) :
    ∀ z, VLine (g x z) :=
  fin_forward_all (fun z hz => vline_next _ _ hz (hg x z).2.1 (hc _ _)) h

/-- A cornerless horizontal border cannot coexist with any vertical border. -/
theorem hline_excludes_vline {g : Fin m → Fin n → Tile} (hg : Toroidal g)
    (hc : ∀ x y, ¬ Corner (g x y)) {x : Fin m} {y : Fin n} (h : HLine (g x y)) :
    ∀ u v, ¬ VLine (g u v) := by
  intro u v hv
  exact lines_disjoint _ (hline_row hg hc h u) (vline_column hg hc hv y)

theorem vline_excludes_hline {g : Fin m → Fin n → Tile} (hg : Toroidal g)
    (hc : ∀ x y, ¬ Corner (g x y)) {x : Fin m} {y : Fin n} (h : VLine (g x y)) :
    ∀ u v, ¬ HLine (g u v) := by
  intro u v hh
  exact hline_excludes_vline hg hc hh x y h

/-- The finite diagonal orbit cannot emit a ray that has no possible receiver.
This is the infinite-straight-border obstruction in Lemma 4/Figure 11(ii). -/
theorem no_corner_implies_internal {g : Fin m → Fin n → Tile} (hg : Toroidal g)
    (hc : ∀ x y, ¬ Corner (g x y)) : ∀ x y, Internal (g x y) := by
  intro x y
  have hh : ¬ HLine (g x y) := by
    intro h
    have hv := hline_excludes_vline hg hc h
    have hdown : ∀ p : Fin m × Fin n, g p.1 p.2 = .down → g (p.1 + 1) (p.2 + 1) = .down := by
      intro p hp
      exact down_next _ _ (Or.inl hp) (hg _ _).2.2 (hv _ _) (hc _ _)
    have hup : ∀ p : Fin m × Fin n, g (p.1 + 1) (p.2 + 1) = .up → g p.1 p.2 = .up := by
      intro p hp
      exact up_prev _ _ (Or.inl hp) (hg _ _).2.2 (hv _ _) (hc _ _)
    rcases h with h | h
    · have hn := down_next _ _ (Or.inr h) (hg x y).2.2 (hv _ _) (hc _ _)
      have he := finite_closed_reverse diagonal_injective hdown (x, y) hn
      rw [h] at he
      cases he
    · obtain ⟨p, hp⟩ := Finite.surjective_of_injective diagonal_injective (x, y)
      have hn : g (p.1 + 1) (p.2 + 1) = .south :=
        (congrArg (fun z => g z.1 z.2) hp).trans h
      have hu := up_prev _ _ (Or.inr hn) (hg _ _).2.2 (hv _ _) (hc _ _)
      have he := finite_closed_forward (P := fun p : Fin m × Fin n => g p.1 p.2 = .up)
        diagonal_injective hup p hu
      rw [hn] at he
      cases he
  have hv : ¬ VLine (g x y) := by
    intro h
    have hh' := vline_excludes_hline hg hc h
    have hup : ∀ p : Fin m × Fin n, g p.1 p.2 = .up → g (p.1 + 1) (p.2 + 1) = .up := by
      intro p hp
      exact up_next _ _ (Or.inl hp) (hg _ _).2.2 (hh' _ _) (hc _ _)
    have hdown : ∀ p : Fin m × Fin n, g (p.1 + 1) (p.2 + 1) = .down → g p.1 p.2 = .down := by
      intro p hp
      exact down_prev _ _ (Or.inl hp) (hg _ _).2.2 (hh' _ _) (hc _ _)
    rcases h with h | h
    · have hn := up_next _ _ (Or.inr h) (hg x y).2.2 (hh' _ _) (hc _ _)
      have he := finite_closed_reverse diagonal_injective hup (x, y) hn
      rw [h] at he
      cases he
    · obtain ⟨p, hp⟩ := Finite.surjective_of_injective diagonal_injective (x, y)
      have hn : g (p.1 + 1) (p.2 + 1) = .east :=
        (congrArg (fun z => g z.1 z.2) hp).trans h
      have hd := down_prev _ _ (Or.inr hn) (hg _ _).2.2 (hh' _ _) (hc _ _)
      have he := finite_closed_forward (P := fun p : Fin m × Fin n => g p.1 p.2 = .down)
        diagonal_injective hdown p hd
      rw [hn] at he
      cases he
  have hcorner := hc x y
  cases ht : g x y <;> simp_all [Internal, HLine, VLine, Corner]

theorem border_forces_corner {g : Fin m → Fin n → Tile} (hg : Toroidal g)
    (hb : ∃ x y, ¬ Internal (g x y)) : ∃ x y, Corner (g x y) := by
  by_contra h
  push Not at h
  obtain ⟨x, y, hb⟩ := hb
  exact hb (no_corner_implies_internal hg h x y)

/-- Corner existence cannot mean only a southeast/east turn: a northwest
seed specifically must occur somewhere in the finite border system. -/
theorem corner_forces_nw {g : Fin m → Fin n → Tile} (hg : Toroidal g)
    (hc : ∃ x y, Corner (g x y)) : ∃ x y, g x y = .nw := by
  by_contra hnw
  push Not at hnw
  have hvi : Function.Injective (fun p : Fin m × Fin n => (p.1, p.2 + 1)) := by
    intro a b h
    apply Prod.ext
    · simpa only using congrArg Prod.fst h
    · exact add_right_cancel (congrArg Prod.snd h)
  have hhi : Function.Injective (fun p : Fin m × Fin n => (p.1 + 1, p.2)) := by
    intro a b h
    apply Prod.ext
    · exact add_right_cancel (congrArg Prod.fst h)
    · simpa only using congrArg Prod.snd h
  have hsw : ∀ x y, g x y ≠ .sw := by
    have hw : ∀ p : Fin m × Fin n, g p.1 (p.2 + 1) = .west → g p.1 p.2 = .west := by
      intro p hp
      exact west_predecessor _ _ (Or.inl hp) (hg _ _).2.1 (hnw _ _)
    have hw' := finite_closed_forward (P := fun p : Fin m × Fin n => g p.1 p.2 = .west) hvi hw
    intro x y he
    obtain ⟨p, hp⟩ := Finite.surjective_of_injective hvi (x, y)
    have he' : g p.1 (p.2 + 1) = .sw := (congrArg (fun z => g z.1 z.2) hp).trans he
    have hpw := west_predecessor _ _ (Or.inr he') (hg _ _).2.1 (hnw _ _)
    have hbad := hw' p hpw
    rw [he'] at hbad
    cases hbad
  have hse : ∀ x y, g x y ≠ .se := by
    have hs : ∀ p : Fin m × Fin n, g (p.1 + 1) p.2 = .south → g p.1 p.2 = .south := by
      intro p hp
      exact south_predecessor _ _ (Or.inl hp) (hg _ _).1 (hsw _ _)
    have hs' := finite_closed_forward (P := fun p : Fin m × Fin n => g p.1 p.2 = .south) hhi hs
    intro x y he
    obtain ⟨p, hp⟩ := Finite.surjective_of_injective hhi (x, y)
    have he' : g (p.1 + 1) p.2 = .se := (congrArg (fun z => g z.1 z.2) hp).trans he
    have hps := south_predecessor _ _ (Or.inr he') (hg _ _).1 (hsw _ _)
    have hbad := hs' p hps
    rw [he'] at hbad
    cases hbad
  have hne : ∀ x y, g x y ≠ .ne := by
    have he : ∀ p : Fin m × Fin n, g p.1 p.2 = .east → g p.1 (p.2 + 1) = .east := by
      intro p hp
      exact east_successor _ _ (Or.inl hp) (hg _ _).2.1 (hse _ _)
    have he' := finite_closed_reverse hvi he
    intro x y hh
    have hnext := east_successor _ _ (Or.inr hh) (hg x y).2.1 (hse _ _)
    have hbad := he' (x, y) hnext
    rw [hh] at hbad
    cases hbad
  obtain ⟨x, y, h | h | h | h⟩ := hc
  · exact hnw x y h
  · exact hne x y h
  · exact hse x y h
  · exact hsw x y h

theorem border_forces_nw {g : Fin m → Fin n → Tile} (hg : Toroidal g)
    (hb : ∃ x y, ¬ Internal (g x y)) : ∃ x y, g x y = .nw :=
  corner_forces_nw hg (border_forces_corner hg hb)

end PeriodicDomino.Internal.HaltingToTiling.BoardBorderTiles
