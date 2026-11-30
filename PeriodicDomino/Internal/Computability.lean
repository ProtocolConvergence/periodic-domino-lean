module

/- Formal computability of the unchanged finite Wang-to-CircLife encoder. -/
public import PeriodicDomino.Internal.Encoding
public import PeriodicDomino.Internal.FiniteComputability

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Wang
open PeriodicDomino.Internal

open Primrec FiniteComputability

theorem Tile.primrec_code : Primrec Tile.codeEquiv := by
  exact Primrec.encode_iff.mp Primrec.encode

theorem Tile.primrec_W : Primrec Tile.W := fst.comp Tile.primrec_code
theorem Tile.primrec_N : Primrec Tile.N := fst.comp (snd.comp Tile.primrec_code)
theorem Tile.primrec_S : Primrec Tile.S := fst.comp (snd.comp (snd.comp Tile.primrec_code))
theorem Tile.primrec_E : Primrec Tile.E := snd.comp (snd.comp (snd.comp Tile.primrec_code))

/-- NW uniqueness as a bounded pairwise test on the finite source. -/
def NwUnique (tiles : Finset Tile) : Prop :=
  ∀ a ∈ elements tiles, ∀ b ∈ elements tiles,
    a.N = b.N → a.W = b.W → a = b

instance (tiles : Finset Tile) : Decidable (NwUnique tiles) := by
  unfold NwUnique
  infer_instance

theorem nwUnique_iff (tiles : Finset Tile) : NwUnique tiles ↔
    ∀ n w, (tiles.filter fun t => t.N = n ∧ t.W = w).card ≤ 1 := by
  simp only [NwUnique, mem_elements]
  constructor
  · intro h n w
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    exact h a ha.1 b hb.1 (ha.2.1.trans hb.2.1.symm) (ha.2.2.trans hb.2.2.symm)
  · intro h a ha b hb hn hw
    have hcard := Finset.card_le_one.mp (h a.N a.W)
    exact hcard a (by simp [ha]) b (by simp [hb, ← hn, ← hw])

theorem primrec_nwUnique : PrimrecPred NwUnique := by
  have hpair : PrimrecRel (fun a b : Tile => a.N = b.N → a.W = b.W → a = b) := by
    have h := ((Primrec.eq.comp (Tile.primrec_N.comp fst) (Tile.primrec_N.comp snd)).not.or
      ((Primrec.eq.comp (Tile.primrec_W.comp fst) (Tile.primrec_W.comp snd)).not.or
        (Primrec.eq.comp (show Primrec (@Prod.fst Tile Tile) from fst) snd)))
    exact h.of_eq (by simp [imp_iff_not_or])
  have hinner : PrimrecRel (fun b a : Tile => a.N = b.N → a.W = b.W → a = b) :=
    hpair.comp snd fst
  have houter : PrimrecRel (fun a (l : List Tile) =>
      ∀ b ∈ l, a.N = b.N → a.W = b.W → a = b) :=
    hinner.forall_mem_list.comp snd fst
  exact houter.forall_mem_list.comp primrec_elements primrec_elements

instance : Primcodable {tiles : Finset Tile // NwUnique tiles} :=
  Primcodable.subtype primrec_nwUnique

/-- The NW proof field is precisely the primitive-recursive bounded test. -/
def NwDeterministicTileSet.codeEquiv :
    NwDeterministicTileSet ≃ {tiles : Finset Tile // NwUnique tiles} where
  toFun ts := ⟨ts.tiles, (nwUnique_iff _).mpr ts.nw_deterministic⟩
  invFun ts := ⟨ts.val, (nwUnique_iff _).mp ts.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable NwDeterministicTileSet :=
  Primcodable.ofEquiv _ NwDeterministicTileSet.codeEquiv

theorem primrec_tiles : Primrec NwDeterministicTileSet.tiles :=
  Primrec.subtype_val.comp (Primrec.of_equiv (e := NwDeterministicTileSet.codeEquiv))

/-- Future source translations need computability of their finite tiles only;
constructing the NW proof field adds no hidden algorithmic obligation. -/
theorem computable_nwTileSet_iff {α : Type} [Primcodable α]
    {f : α → NwDeterministicTileSet} :
    Computable f ↔ Computable (fun a => (f a).tiles) :=
  ⟨fun h => primrec_tiles.to_comp.comp h,
    fun h => Computable.encode_iff.mp (Computable.encode.comp h)⟩

/-- Forget the NW proof field; the encoder itself is defined on every finite
source alphabet. This is definitionally the original public encoder. -/
def tilesToCirclife (tiles : Finset Tile) : Problem :=
  let ξ : Xi := (tiles.biUnion blockTiles).image fun tile =>
    (tile.colorW.toGenome, tile.colorN.toGenome, tile.colorSE.toGenome)
  { genomes := genomesOfXi ξ, xi := ξ }

@[simp] theorem tilesToCirclife_tiles (ts : NwDeterministicTileSet) :
    tilesToCirclife ts.tiles = tileSetToCirclife ts := rfl

/-- A list presentation used only to prove computability. The equality below
checks these arithmetic formulas against the original action-color encoder. -/
def standardActions (t : Tile) : List (Genome × Genome × Genome) :=
  let wh := 16 * t.W + 1
  let nv := 16 * t.N + 2
  let se := 16 * cantorPair t.S t.E + 3
  let ehh := 16 * t.E + 4
  let eh := 16 * t.E + 1
  let svv := 16 * t.S + 5
  let sv := 16 * t.S + 2
  [(wh, nv, se), (se, 6, ehh), (ehh, 9, eh),
    (7, se, svv), (svv, ehh, 8), (8, eh, 7),
    (9, svv, sv), (sv, 8, 6), (6, 7, 9)]

def tileActions (t : Tile) : List (Genome × Genome × Genome) :=
  standardActions t ++ (standardActions t).map (fun p => (p.2.1, p.1, p.2.2))

theorem tileActions_toFinset (t : Tile) :
    (tileActions t).toFinset = (blockTiles t).image (fun tile =>
      (tile.colorW.toGenome, tile.colorN.toGenome, tile.colorSE.toGenome)) := by
  ext p
  simp [tileActions, standardActions, blockTiles, ActionColor.toGenome]
  tauto

theorem primrec_cantorPair : Primrec₂ cantorPair :=
  nat_add.comp
    (nat_div.comp (nat_mul.comp (nat_add.comp fst snd)
      (nat_add.comp (nat_add.comp fst snd) (const 1))) (const 2)) snd

theorem primrec_standardActions : Primrec standardActions := by
  have hwh := nat_add.comp (nat_mul.comp (const 16) Tile.primrec_W) (const 1)
  have hnv := nat_add.comp (nat_mul.comp (const 16) Tile.primrec_N) (const 2)
  have hse := nat_add.comp (nat_mul.comp (const 16)
    (primrec_cantorPair.comp Tile.primrec_S Tile.primrec_E)) (const 3)
  have hehh := nat_add.comp (nat_mul.comp (const 16) Tile.primrec_E) (const 4)
  have heh := nat_add.comp (nat_mul.comp (const 16) Tile.primrec_E) (const 1)
  have hsvv := nat_add.comp (nat_mul.comp (const 16) Tile.primrec_S) (const 5)
  have hsv := nat_add.comp (nat_mul.comp (const 16) Tile.primrec_S) (const 2)
  exact list_cons.comp (hwh.pair (hnv.pair hse)) <|
    list_cons.comp (hse.pair ((const 6).pair hehh)) <|
    list_cons.comp (hehh.pair ((const 9).pair heh)) <|
    list_cons.comp ((const 7).pair (hse.pair hsvv)) <|
    list_cons.comp (hsvv.pair (hehh.pair (const 8))) <|
    list_cons.comp ((const 8).pair (heh.pair (const 7))) <|
    list_cons.comp ((const 9).pair (hsvv.pair hsv)) <|
    list_cons.comp (hsv.pair ((const 8).pair (const 6))) <|
    list_cons.comp (const (6, 7, 9)) (const [])

theorem primrec_tileActions : Primrec tileActions :=
  list_append.comp primrec_standardActions
    (list_map primrec_standardActions
      ((pair (fst.comp snd) (pair fst (snd.comp snd))).comp snd).to₂)

def actionList (tiles : Finset Tile) : List (Genome × Genome × Genome) :=
  (elements tiles).flatMap tileActions

theorem primrec_actionList : Primrec actionList :=
  list_flatMap primrec_elements (primrec_tileActions.comp snd).to₂

theorem actionList_toFinset (tiles : Finset Tile) :
    (actionList tiles).toFinset = (tilesToCirclife tiles).xi := by
  ext p
  simp only [actionList, List.mem_toFinset, List.mem_flatMap, mem_elements,
    tilesToCirclife, Finset.mem_image, Finset.mem_biUnion]
  constructor
  · rintro ⟨t, ht, hp⟩
    have hp' := List.mem_toFinset.mpr hp
    rw [tileActions_toFinset] at hp'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp'
    exact ⟨b, ⟨t, ht, hb⟩, rfl⟩
  · rintro ⟨b, ⟨t, ht, hb⟩, rfl⟩
    refine ⟨t, ht, List.mem_toFinset.mp ?_⟩
    rw [tileActions_toFinset]
    exact Finset.mem_image.mpr ⟨b, hb, rfl⟩

theorem computable_tilesToCirclife_xi :
    Computable (fun tiles => (tilesToCirclife tiles).xi) :=
  (computable_toFinset.comp primrec_actionList.to_comp).of_eq actionList_toFinset

/-- All alphabet entries are collected from the same finite rule list. -/
def genomeList (tiles : Finset Tile) : List Genome :=
  (actionList tiles).flatMap fun p => [p.1, p.2.1, p.2.2]

theorem primrec_genomeList : Primrec genomeList :=
  list_flatMap primrec_actionList
    ((list_cons.comp fst (list_cons.comp (fst.comp snd)
      (list_cons.comp (snd.comp snd) (const [])))).comp snd).to₂

theorem genomeList_toFinset (tiles : Finset Tile) :
    (genomeList tiles).toFinset = (tilesToCirclife tiles).genomes := by
  have hmem (p) : p ∈ actionList tiles ↔ p ∈ (tilesToCirclife tiles).xi := by
    rw [← List.mem_toFinset, actionList_toFinset]
  ext g
  simp only [genomeList, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false, hmem]
  change (∃ p ∈ (tilesToCirclife tiles).xi, g = p.1 ∨ g = p.2.1 ∨ g = p.2.2) ↔
    g ∈ genomesOfXi (tilesToCirclife tiles).xi
  simp only [genomesOfXi, Finset.mem_union, Finset.mem_image]
  aesop

theorem computable_tilesToCirclife_genomes :
    Computable (fun tiles => (tilesToCirclife tiles).genomes) :=
  (computable_toFinset.comp primrec_genomeList.to_comp).of_eq genomeList_toFinset

/-- Formal computability under the existing `Problem`/finite-set encodings. -/
theorem computable_tilesToCirclife : Computable tilesToCirclife := by
  apply Computable.encode_iff.mp
  exact Computable.encode.comp
    (computable_tilesToCirclife_genomes.pair computable_tilesToCirclife_xi)

/-- The public encoder is computable, including its proof-carrying NW source. -/
theorem computable_tileSetToCirclife : Computable tileSetToCirclife :=
  computable_tilesToCirclife.comp primrec_tiles.to_comp

end PeriodicDomino.Wang
