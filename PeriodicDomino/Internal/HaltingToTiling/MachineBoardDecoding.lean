module

/-
Decode the original compiled one-vector PDP witness to a genuine H torus.
Conversion is performed on full allowed neighborhoods before any scaffold
projection or square selection. Actual machine payloads and all ports remain.
-/
public import PeriodicDomino.Internal.HaltingToTiling.NeighborhoodPeriodicity
public import PeriodicDomino.Internal.HaltingToTiling.MachineBoardForcing

@[expose] public section

set_option autoImplicit false
open scoped Fin.CommRing

namespace PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles

variable {Γ Q : Type} [Inhabited Γ]

theorem toroidal_of_matches {ts : List (MachineTileAlphabet.Tile Γ Q)} {initial final : Q}
    {n : ℕ} [NeZero n] {g : Fin n → Fin n → Tile Γ Q}
    (ha : ∀ x y, Allowed ts (g x y))
    (hm : ∀ x y, Matches default initial final (g x y) (g (x+1) y) (g x (y+1)) (g (x+1) (y+1))) :
    Toroidal ts initial final g := by
  refine ⟨ha, ⟨fun x y => (ha x y).1, ?_, ?_⟩, ?_⟩
  · intro x y
    exact (hm x y).1.2.2.2.2.1
  · intro x y
    refine ⟨?_, ?_, (hm x y).1.2.2.2.2.2.2.2⟩
    · simpa only [sub_add_cancel] using (hm x (y-1)).1.2.2.2.2.2.2.1
    · simpa only [sub_add_cancel] using (hm (x-1) y).1.2.2.2.2.2.1
  · intro x y
    refine ⟨?_, ?_, (hm x y).2.1⟩
    · simpa only [sub_add_cancel] using (hm x (y-1)).2.2.2
    · simpa only [sub_add_cancel] using (hm (x-1) y).2.2.1

variable [DecidableEq Γ] [DecidableEq Q] [Encodable Γ] [Encodable Q]

/-- Injective tile codes identify every endpoint with the chosen readout;
no alternative payload is substituted when recovering a neighborhood. -/
theorem torus_of_model {ts : List (MachineTileAlphabet.Tile Γ Q)} {initial final : Q}
    (hs : NeighborhoodEncoding.ToroidalModel (blocks ts default initial final)) :
    ∃ k, ∃ g : Fin (k+1) → Fin (k+1) → Tile Γ Q, Toroidal ts initial final g := by
  classical
  obtain ⟨k, s, hs⟩ := hs
  have ht (x y : Fin (k+1)) : ∃ t : Tile Γ Q, Allowed ts t ∧ encodeTile t = s x y := by
    obtain ⟨⟨a,b,c,d⟩, hm, he⟩ := Finset.mem_image.mp (hs x y)
    exact ⟨a, ((mem_rawBlocks _ _ _ _ _ _ _ _).mp hm).1.1, congrArg Prod.fst he⟩
  choose g ha he using ht
  refine ⟨k, g, toroidal_of_matches ha ?_⟩
  intro x y
  obtain ⟨⟨a,b,c,d⟩, hm, hq⟩ := Finset.mem_image.mp (hs x y)
  have hmatch := ((mem_rawBlocks _ _ _ _ _ _ _ _).mp hm).2
  have hcode : encodeBlock (a,b,c,d) = encodeBlock (g x y, g (x+1) y, g x (y+1), g (x+1) (y+1)) := by
    simpa only [encodeBlock, he] using hq
  simp only [encodeBlock, Prod.mk.injEq] at hcode
  obtain ⟨ha', hb', hc', hd'⟩ := hcode
  have ha' := encodeTile_injective ha'
  have hb' := encodeTile_injective hb'
  have hc' := encodeTile_injective hc'
  have hd' := encodeTile_injective hd'
  simpa only [ha', hb', hc', hd'] using hmatch

/-- Arbitrary original compiled periodic witnesses, not just axis-periodic
input configurations, give an actual positive square H torus. -/
theorem torus_of_pdp {rows : List (MachineTiles.Command Γ Q)} (hf : MachineTiles.Functional rows)
    {ts : List (MachineTileAlphabet.Tile Γ Q)}
    (hv : ∀ m ∈ ts, MachineTileAlphabet.Valid rows m) {initial final : Q}
    (hp : PeriodicDomino.Wang.PDP (compile hf hv default initial final)) :
    ∃ k, ∃ g : Fin (k+1) → Fin (k+1) → Tile Γ Q, Toroidal ts initial final g :=
  torus_of_model ((NeighborhoodEncoding.pdp_iff_toroidalModel _ _).mp hp)

end PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles
