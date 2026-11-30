module

public import PeriodicDomino.Basic
public import PeriodicDomino.Internal.ActionEncoding
public import PeriodicDomino.Internal.ActionDecoding
public import PeriodicDomino.Internal.Computability

@[expose] public section

namespace PeriodicDomino.Wang.ActionWang
open PeriodicDomino.Internal FiniteComputability Primrec

def asTile (r : ℕ × ℕ × ℕ) : Tile := ⟨r.1, r.2.1, r.2.2, r.2.2⟩

def tiles (ξ : Xi) : Finset Tile := ξ.image asTile

theorem mem_tiles {ξ : Xi} {t : Tile} :
    t ∈ tiles ξ ↔ (t.W, t.N, t.E) ∈ ξ ∧ t.S = t.E := by
  constructor
  · intro h
    obtain ⟨⟨w,n,c⟩, hr, rfl⟩ := Finset.mem_image.mp h
    exact ⟨hr,rfl⟩
  · rintro ⟨hr, hse⟩
    refine Finset.mem_image.mpr ⟨(t.W,t.N,t.E),hr,?_⟩
    cases t; simp_all [asTile]

theorem periodic_iff (ξ : Xi) : HasPeriodicTiling (tiles ξ) ↔ Nonempty (ActionTorus ξ) := by
  rw [actionTorus_iff_periodicActionTiling]
  constructor
  · rintro ⟨f, h, w, ⟨south, east, mem⟩, hh, hw, pr, pc⟩
    refine ⟨⟨w, h, hw, hh, fun x y => (f y x).E,
      fun x y => congrArg Tile.E (pc y x), fun x y => congrArg Tile.E (pr y x), ?_⟩⟩
    intro x y
    have west := east y (x-1)
    have north := south (y-1) x
    simp only [sub_add_cancel] at west north
    rw [west, ← (mem_tiles.mp (mem (y-1) x)).2, north]
    exact (mem_tiles.mp (mem y x)).1
  · rintro ⟨a⟩
    let f (r c : ℤ) := asTile (a.color (c-1) r, a.color c (r-1), a.color c r)
    refine ⟨f, a.height, a.width, ⟨?_, ?_, fun r c =>
      Finset.mem_image.mpr ⟨_, a.action c r, rfl⟩⟩, a.height_pos, a.width_pos, ?_, ?_⟩
    · simp [f, asTile]
    · simp [f, asTile]
    · intro r c
      simp only [f, show r+(a.height:ℤ)-1=r-1+a.height by ring, a.periodic_y]
    · intro r c
      simp only [f, show c+(a.width:ℤ)-1=c-1+a.width by ring, a.periodic_x]

def encoded (ts : NwDeterministicTileSet) : Finset Tile := tiles (tileSetToCirclife ts).xi

theorem encoded_correct (ts : NwDeterministicTileSet) : PDP ts ↔ HasPeriodicTiling (encoded ts) :=
  ⟨fun h => (periodic_iff _).mpr (pdp_to_actionTorus ts h),
   fun h => ((periodic_iff _).mp h).elim (encoded_actionTorus_to_PDP ts)⟩

theorem primrec_asTile : Primrec asTile := by
  apply Primrec.encode_iff.mp
  change Primrec (fun r : ℕ × ℕ × ℕ => Encodable.encode (r.1,r.2.1,r.2.2,r.2.2))
  exact Primrec.encode.comp (fst.pair ((fst.comp snd).pair ((snd.comp snd).pair (snd.comp snd))))

theorem computable_tiles : Computable tiles := by
  apply (computable_toFinset.comp (list_map primrec_elements (primrec_asTile.comp snd).to₂).to_comp).of_eq
  intro ξ
  ext t
  simp [tiles, mem_elements]

theorem computable_encoded : Computable encoded :=
  computable_tiles.comp (computable_tilesToCirclife_xi.comp primrec_tiles.to_comp)

private theorem compatible_of_inputs {ξ : Xi} {a b : ℕ} (h : Compatible (tiles ξ) a b) :
    compatible ξ a b := by
  obtain ⟨t,ht,hp⟩ := h
  have hr := (mem_tiles.mp ht).1
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨_, mem_children_of_rule hr⟩
  · exact (compatible_comm _ _ _).mp ⟨_, mem_children_of_rule hr⟩

theorem encoded_restricted (ts : NwDeterministicTileSet) :
    let s := encoded ts
    NWDeterministic s ∧ NWCommutative s ∧ SEIdentical s ∧
      ParentIncompatible s ∧ GrandparentIncompatible s := by
  let p := tileSetToCirclife ts
  have hd : p.deterministic := tileSetToCirclife_deterministic ts
  have hc : p.commutative := tileSetToCirclife_commutative ts
  have hp : p.noParentSpawn := tileSetToCirclife_noParentSpawn ts
  have hg : p.noGrandparentSpawn := tileSetToCirclife_noGrandparentSpawn ts
  refine ⟨?_, ?_, fun _ ht => (mem_tiles.mp ht).2, ?_, ?_⟩
  · intro t ht u hu hn hw
    obtain ⟨rt,st⟩ := mem_tiles.mp ht
    obtain ⟨ru,su⟩ := mem_tiles.mp hu
    rw [← hw, ← hn] at ru
    have he := hd _ _ _ _ (mem_children_of_rule rt) (mem_children_of_rule ru)
    cases t; cases u; simp_all
  · intro t ht
    obtain ⟨rt,st⟩ := mem_tiles.mp ht
    exact mem_tiles.mpr ⟨hc _ _ _ rt,st⟩
  · intro t ht
    have h := hp _ _ _ (mem_children_of_rule (mem_tiles.mp ht).1)
    exact ⟨fun ha => h.1 (compatible_of_inputs ha), fun ha =>
      h.2 ((compatible_comm _ _ _).mp (compatible_of_inputs ha))⟩
  · intro t ht u hu chain
    have rt := (mem_tiles.mp ht).1
    have ru := (mem_tiles.mp hu).1
    have through : ∃ other, u.E ∈ children p.xi t.E other := by
      rcases chain with h | h
      · exact ⟨u.N, h ▸ mem_children_of_rule ru⟩
      · exact ⟨u.W, h ▸ mem_children_of_rule (hc _ _ _ ru)⟩
    obtain ⟨o, ho⟩ := through
    exact ⟨fun ha => hg _ _ _ o _ (mem_children_of_rule rt) ho (compatible_of_inputs ha),
      fun ha => hg _ _ _ o _ (mem_children_of_rule (hc _ _ _ rt)) ho (compatible_of_inputs ha)⟩

end PeriodicDomino.Wang.ActionWang
