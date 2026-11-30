module

/- Decode a genuine periodic action tiling into source Wang tiles.
The physical-to-action normalization theorem is not used here. -/
public import PeriodicDomino.Internal.ActionOrientation

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Wang
open PeriodicDomino.Internal

/-- The nine standard payload-bearing rules, without their transposes. -/
def StandardAction (t : Tile) (a b c : Genome) : Prop :=
  (a,b,c) = t.seedAction ∨
  (a,b,c) = (ActionColor.toGenome (.southEast t.S t.E), 6,
    ActionColor.toGenome (.eastHH t.E)) ∨
  (a,b,c) = (ActionColor.toGenome (.eastHH t.E), 9,
    ActionColor.toGenome (.edgeH t.E)) ∨
  (a,b,c) = (7, ActionColor.toGenome (.southEast t.S t.E),
    ActionColor.toGenome (.southVV t.S)) ∨
  (a,b,c) = (ActionColor.toGenome (.southVV t.S),
    ActionColor.toGenome (.eastHH t.E), 8) ∨
  (a,b,c) = (8, ActionColor.toGenome (.edgeH t.E), 7) ∨
  (a,b,c) = (9, ActionColor.toGenome (.southVV t.S),
    ActionColor.toGenome (.edgeV t.S)) ∨
  (a,b,c) = (ActionColor.toGenome (.edgeV t.S), 8, 6) ∨
  (a,b,c) = (6, 7, 9)

/-- Global standard orientation selects exactly the nine untransposed rules
of actual source tiles. Payloads are not inferred merely from role numbers. -/
theorem standardAction_of_xi (ts : NwDeterministicTileSet) {a b c : Genome}
    (h : (a,b,c) ∈ (tileSetToCirclife ts).xi)
    (hs : StandardRoles (a % 16) (b % 16) (c % 16)) :
    ∃ t ∈ ts.tiles, StandardAction t a b c := by
  obtain ⟨bt, hbt, heq⟩ := Finset.mem_image.mp h
  obtain ⟨t, ht, hbt⟩ := Finset.mem_biUnion.mp hbt
  cases heq
  refine ⟨t, ht, ?_⟩
  simp only [blockTiles, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, exists_eq_or_imp, exists_eq_left] at hbt
  rcases hbt with hbt | hbt
  all_goals rcases hbt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp_all [StandardAction, Tile.seedAction, StandardRoles,
    ActionColor.toGenome, Nat.add_mod]

/-- The role-3 output is exactly the information-bearing seed action. -/
theorem StandardAction.seed_of_role_three {t : Tile} {a b c : Genome}
    (h : StandardAction t a b c) (hr : c % 16 = 3) :
    (a,b,c) = t.seedAction := by
  rcases h with h | h | h | h | h | h | h | h | h
  · exact h
  all_goals cases h
  all_goals simp [ActionColor.toGenome, Nat.add_mod] at hr

/-- The east payload traverses the first internal horizontal wire. -/
theorem StandardAction.eastHH_of_southEast {t : Tile} {a b c : Genome} {s e : ℕ}
    (h : StandardAction t a b c) (ha : a = ActionColor.toGenome (.southEast s e)) :
    c = ActionColor.toGenome (.eastHH e) := by
  rcases h with h | h | h | h | h | h | h | h | h
  all_goals cases h
  all_goals try { have he := ActionColor.toGenome_injective ha; cases he; rfl }
  all_goals simp only [ActionColor.toGenome, Genome] at ha ⊢
  all_goals omega

/-- The second horizontal wire exposes the east source edge. -/
theorem StandardAction.edgeH_of_eastHH {t : Tile} {a b c : Genome} {e : ℕ}
    (h : StandardAction t a b c) (ha : a = ActionColor.toGenome (.eastHH e)) :
    c = ActionColor.toGenome (.edgeH e) := by
  rcases h with h | h | h | h | h | h | h | h | h
  all_goals cases h
  all_goals try { have he := ActionColor.toGenome_injective ha; cases he; rfl }
  all_goals simp only [ActionColor.toGenome, Genome] at ha ⊢
  all_goals omega

/-- The south payload traverses the first internal vertical wire. -/
theorem StandardAction.southVV_of_southEast {t : Tile} {a b c : Genome} {s e : ℕ}
    (h : StandardAction t a b c) (hb : b = ActionColor.toGenome (.southEast s e)) :
    c = ActionColor.toGenome (.southVV s) := by
  rcases h with h | h | h | h | h | h | h | h | h
  all_goals cases h
  all_goals try { have he := ActionColor.toGenome_injective hb; cases he; rfl }
  all_goals simp only [ActionColor.toGenome, Genome] at hb ⊢
  all_goals omega

/-- The second vertical wire exposes the south source edge. -/
theorem StandardAction.edgeV_of_southVV {t : Tile} {a b c : Genome} {s : ℕ}
    (h : StandardAction t a b c) (hb : b = ActionColor.toGenome (.southVV s)) :
    c = ActionColor.toGenome (.edgeV s) := by
  rcases h with h | h | h | h | h | h | h | h | h
  all_goals cases h
  all_goals try { have he := ActionColor.toGenome_injective hb; cases he; rfl }
  all_goals simp only [ActionColor.toGenome, Genome] at hb ⊢
  all_goals omega

/-- Decode a standard action plane with any nonzero horizontal period.
The witness uses actual source tiles, with both source-edge seams proved. -/
theorem standard_action_plane_to_PDP (ts : NwDeterministicTileSet)
    (v : ℤ → ℤ → Genome)
    (ha : ∀ x y, (v (x-1) y, v x (y-1), v x y) ∈ (tileSetToCirclife ts).xi)
    (hs : ∀ x y, StandardRoles (v (x-1) y % 16) (v x (y-1) % 16) (v x y % 16))
    (period : ℤ) (hperiod : period ≠ 0)
    (hp : ∀ x y, v (x+period) y = v x y) : PDP ts := by
  classical
  let X (x : ℤ) := 3*x - (roleCol (v 0 0 % 16) : ℤ)
  let Y (y : ℤ) := 3*y - (roleRow (v 0 0 % 16) : ℤ)
  have hrole (x y : ℤ) : v (X x) (Y y) % 16 = 3 :=
    standardRoles_plane_seeds (fun x y => v x y % 16) hs x y
  have hseed (x y : ℤ) : ∃ t ∈ ts.tiles,
      (v (X x - 1) (Y y), v (X x) (Y y - 1), v (X x) (Y y)) = t.seedAction := by
    obtain ⟨t, ht, hact⟩ := standardAction_of_xi ts (ha (X x) (Y y)) (hs (X x) (Y y))
    exact ⟨t, ht, hact.seed_of_role_three (hrole x y)⟩
  let f (x y : ℤ) := Classical.choose (hseed x y)
  have hf (x y : ℤ) : f x y ∈ ts.tiles ∧
      (v (X x - 1) (Y y), v (X x) (Y y - 1), v (X x) (Y y)) = (f x y).seedAction :=
    Classical.choose_spec (hseed x y)
  have hfields (x y : ℤ) :
      v (X x - 1) (Y y) = ActionColor.toGenome (.edgeH (f x y).W) ∧
      v (X x) (Y y - 1) = ActionColor.toGenome (.edgeV (f x y).N) ∧
      v (X x) (Y y) = ActionColor.toGenome (.southEast (f x y).S (f x y).E) := by
    simpa only [Tile.seedAction, Prod.mk.injEq] using (hf x y).2
  refine ⟨f, ?_, ?_, fun x y => (hf x y).1, period, 0, Or.inl hperiod, ?_⟩
  · intro x y
    obtain ⟨t₁, _, ht₁⟩ := standardAction_of_xi ts (ha (X x+1) (Y y)) (hs _ _)
    have he₁ := ht₁.eastHH_of_southEast (by simpa using (hfields x y).2.2)
    obtain ⟨t₂, _, ht₂⟩ := standardAction_of_xi ts (ha (X x+2) (Y y)) (hs _ _)
    have he₂ := ht₂.edgeH_of_eastHH (e := (f x y).E) (by
      rw [show X x+2-1 = X x+1 by omega]
      exact he₁)
    have hn := (hfields (x+1) y).1
    have hx : X (x+1)-1 = X x+2 := by dsimp [X]; ring
    rw [hx, he₂] at hn
    exact ActionColor.edgeH.inj (ActionColor.toGenome_injective hn)
  · intro x y
    obtain ⟨t₁, _, ht₁⟩ := standardAction_of_xi ts (ha (X x) (Y y+1)) (hs _ _)
    have he₁ := ht₁.southVV_of_southEast (by simpa using (hfields x y).2.2)
    obtain ⟨t₂, _, ht₂⟩ := standardAction_of_xi ts (ha (X x) (Y y+2)) (hs _ _)
    have he₂ := ht₂.edgeV_of_southVV (s := (f x y).S) (by
      rw [show Y y+2-1 = Y y+1 by omega]
      exact he₁)
    have hn := (hfields x (y+1)).2.1
    have hy : Y (y+1)-1 = Y y+2 := by dsimp [Y]; ring
    rw [hy, he₂] at hn
    exact ActionColor.edgeV.inj (ActionColor.toGenome_injective hn)
  · intro x y
    have hp₃ (z w : ℤ) : v (z+3*period) w = v z w := by
      calc
        v (z+3*period) w = v (((z+period)+period)+period) w := by
          rw [show z+3*period = ((z+period)+period)+period by ring]
        _ = v z w := by rw [hp, hp, hp]
    have hx : X (x+period) = X x+3*period := by dsimp [X]; ring
    have hx' : X (x+period)-1 = (X x-1)+3*period := by rw [hx]; ring
    apply Tile.seedAction_injective
    rw [← (hf (x+period) (y+0)).2, ← (hf x y).2]
    simp only [add_zero]
    rw [hx', hx]
    simp only [hp₃]

/-- Every encoded action torus decodes to a periodic source Wang tiling.
The global orientation may be transposed, but cannot vary over the plane. -/
theorem encoded_actionTorus_to_PDP (ts : NwDeterministicTileSet)
    (a : ActionTorus (tileSetToCirclife ts).xi) : PDP ts := by
  let plane := a.toTiling
  rcases PeriodicActionTiling.encoded_orientation ts plane with hs | hs
  · exact standard_action_plane_to_PDP ts plane.color plane.action hs
      plane.width (by have := plane.width_pos; omega) plane.periodic_x
  · apply standard_action_plane_to_PDP ts (fun x y => plane.color y x)
      (fun x y => tileSetToCirclife_commutative ts _ _ _ (plane.action y x))
      (fun x y => hs y x) plane.height (by have := plane.height_pos; omega)
    intro x y
    exact plane.periodic_y y x

end PeriodicDomino.Wang
