module

/-
Adapters from actual adjacent tile strips and boundary signatures to the
recursive endpoint relation. No boundary words or global alignment are assumed
by these generic transport lemmas.
-/
public import PeriodicDomino.Internal.HaltingToTiling.RobinsonStripTransfer

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles.StripTransfer

private theorem transfer_cons (across along : Tile → Tile → Prop)
    (b : Tile) (bs : List Tile) (hne : bs ≠ []) (a z : Tile) :
    Transfer across along (b :: bs) a z ↔
      a.val < 40 ∧ across b a ∧ ∃ t, along a t ∧ Transfer across along bs t z := by
  cases bs with
  | nil => exact False.elim (hne rfl)
  | cons c cs => rfl

/-- An actual nonempty strip, with all adjacent edges checked, realizes the
endpoint relation of its actual boundary tiles. -/
theorem transfer_ofFn (across along : Tile → Tile → Prop) {n : ℕ}
    (b f : Fin (n + 1) → Tile) (hi : ∀ i, (f i).val < 40)
    (ha : ∀ i, across (b i) (f i))
    (he : ∀ i : Fin n, along (f i.castSucc) (f i.succ)) :
    Transfer across along (List.ofFn b) (f 0) (f (Fin.last n)) := by
  induction n with
  | zero =>
    change (f 0).val < 40 ∧ across (b 0) (f 0) ∧ f 0 = f 0
    exact ⟨hi 0, ha 0, rfl⟩
  | succ n ih =>
    rw [List.ofFn_succ]
    apply (transfer_cons across along _ _ (by simp) _ _).mpr
    refine ⟨hi 0, ha 0, f 1, he 0, ?_⟩
    exact ih (fun i => b i.succ) (fun i => f i.succ)
      (fun i => hi i.succ) (fun i => ha i.succ) (fun i => he i.succ)

/-- Only the signatures read by the across relation matter. Actual boundary
tiles may differ in bump bits, diagonal labels, or unused edge signatures. -/
theorem transfer_map_congr {σ : Type} (sig : Tile → σ)
    (across along : Tile → Tile → Prop)
    (hsig : ∀ b c, sig b = sig c → ∀ t, across b t ↔ across c t)
    (u v : List Tile) (he : u.map sig = v.map sig) (a z : Tile) :
    Transfer across along u a z ↔ Transfer across along v a z := by
  induction u generalizing v a z with
  | nil =>
    cases v with
    | nil => rfl
    | cons c cs => simp at he
  | cons b bs ih =>
    cases v with
    | nil => simp at he
    | cons c cs =>
      simp only [List.map_cons, List.cons.injEq] at he
      cases bs with
      | nil =>
        cases cs with
        | nil => simp only [Transfer, hsig b c he.1]
        | cons d ds => simp at he
      | cons d ds =>
        cases cs with
        | nil => simp at he
        | cons e es =>
          simp only [Transfer, hsig b c he.1]
          simp_rw [ih (e :: es) he.2]

theorem east_transfer_congr (u v : List Tile)
    (he : u.map (fun t => (data t).arrows.e) = v.map (fun t => (data t).arrows.e))
    (a z : Tile) : Transfer Horizontal Vertical u a z ↔ Transfer Horizontal Vertical v a z :=
  transfer_map_congr _ Horizontal Vertical
    (fun b c h t => by simp only [Horizontal, h]) u v he a z

theorem south_transfer_congr (u v : List Tile)
    (he : u.map (fun t => (data t).arrows.s) = v.map (fun t => (data t).arrows.s))
    (a z : Tile) : Transfer Vertical Horizontal u a z ↔ Transfer Vertical Horizontal v a z :=
  transfer_map_congr _ Vertical Horizontal
    (fun b c h t => by simp only [Vertical, h]) u v he a z

end PeriodicDomino.Internal.HaltingToTiling.RobinsonTiles.StripTransfer
