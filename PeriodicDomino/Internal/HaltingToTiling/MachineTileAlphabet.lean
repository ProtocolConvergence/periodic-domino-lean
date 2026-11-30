module

/-
A finite palette of the actual machine tiles, and its four-edge Wang encoding.
The palette restricts symbols/control tags to explicit finite lists.
MachineTileFinitePatches proves that the initialized staircase witnesses use
this finite palette. MachineTileSquareCompletion and MachineTileSquarePadding
prove prescribed square-boundary correctness and size alignment. The actual
border/scaffold overlay is implemented separately in MachineBoardTiles.

Machine-only tiles always have a constant alphabet tiling. They cannot be used
as the Halting→PDP reduction without initialization and the forcing scaffold.
-/
public import PeriodicDomino.Internal.HaltingToTiling.MachineTiles
public import PeriodicDomino.Internal.HaltingToTiling.NeighborhoodEncoding

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.MachineTileAlphabet

open MachineTiles

variable {Γ Q : Type}

/-- NW corner, N/W edges, SE corner, E/S edges. This is not yet a Wang tile. -/
abbrev Tile (Γ Q : Type) := Corner Γ Q × Option Q × Option Q × Corner Γ Q × Option Q × Option Q

def Valid (rows : List (Command Γ Q)) (t : Tile Γ Q) : Prop :=
  Rule rows t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2

def copy (a : Γ) : Tile Γ Q := ((a, none), none, none, (a, none), none, none)
def mergeNorth (a : Γ) (q : Q) : Tile Γ Q := ((a, none), some q, none, (a, some q), none, none)
def mergeWest (a : Γ) (q : Q) : Tile Γ Q := ((a, none), none, some q, (a, some q), none, none)

def transition (v : Command Γ Q) : Tile Γ Q :=
  match v.2.2.2.2 with
  | none => ((v.2.1, some v.1), none, none, (v.2.2.2.1, some v.2.2.1), none, none)
  | some false => ((v.2.1, some v.1), none, none, (v.2.2.2.1, none), none, some v.2.2.1)
  | some true => ((v.2.1, some v.1), none, none, (v.2.2.2.1, none), some v.2.2.1, none)

def tiles (symbols : List Γ) (states : List Q) (rows : List (Command Γ Q)) : List (Tile Γ Q) :=
  symbols.map copy ++
    symbols.flatMap (fun a => states.flatMap (fun q => [mergeNorth a q, mergeWest a q])) ++
    rows.map transition

theorem transition_valid {rows : List (Command Γ Q)} {v : Command Γ Q} (h : v ∈ rows) :
    Valid rows (transition v) := by
  rcases v with ⟨q, a, q', b, dir⟩
  cases dir with
  | none => exact .stay h
  | some dir => cases dir with
    | false => exact .left h
    | true => exact .right h

theorem mem_tiles_valid (symbols : List Γ) (states : List Q) (rows : List (Command Γ Q))
    {t : Tile Γ Q} (h : t ∈ tiles symbols states rows) : Valid rows t := by
  simp only [tiles, List.mem_append] at h
  rcases h with (hc | hm) | ht
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
    exact .copy a
  · obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hm
    obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .mergeNorth a q
    · exact .mergeWest a q
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    exact transition_valid hv

theorem valid_deterministic {rows : List (Command Γ Q)} (hf : Functional rows)
    {t u : Tile Γ Q} (ht : Valid rows t) (hu : Valid rows u)
    (hc : t.1 = u.1) (hn : t.2.1 = u.2.1) (hw : t.2.2.1 = u.2.2.1) : t = u := by
  rcases t with ⟨c, n, w, d, e, s⟩
  rcases u with ⟨c', n', w', d', e', s'⟩
  cases hc; cases hn; cases hw
  obtain ⟨rfl, rfl, rfl⟩ := rule_deterministic hf ht hu
  rfl

/-- The SE tile reads the NW tile's SE corner, the NE tile's south signal,
and the SW tile's east signal. Every adjacency is checked in some neighborhood. -/
def Matches (a b c d : Tile Γ Q) : Prop :=
  d.1 = a.2.2.2.1 ∧ d.2.1 = b.2.2.2.2.2 ∧ d.2.2.1 = c.2.2.2.2.1

variable [DecidableEq Γ] [DecidableEq Q]

-- The six-field product exceeds the default instance-tree size bound.
set_option synthInstance.maxSize 256 in
instance : DecidableEq (Tile Γ Q) :=
  inferInstanceAs (DecidableEq ((Γ × Option Q) × Option Q × Option Q ×
    (Γ × Option Q) × Option Q × Option Q))

instance (a b c d : Tile Γ Q) : Decidable (Matches a b c d) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def rawBlocks (ts : List (Tile Γ Q)) : Finset (Tile Γ Q × Tile Γ Q × Tile Γ Q × Tile Γ Q) :=
  (ts.toFinset ×ˢ (ts.toFinset ×ˢ (ts.toFinset ×ˢ ts.toFinset))).filter
    fun p => Matches p.1 p.2.1 p.2.2.1 p.2.2.2

theorem mem_rawBlocks (ts : List (Tile Γ Q)) (a b c d : Tile Γ Q) :
    (a, b, c, d) ∈ rawBlocks ts ↔
      (a ∈ ts ∧ b ∈ ts ∧ c ∈ ts ∧ d ∈ ts) ∧ Matches a b c d := by
  simp [rawBlocks]

variable [Encodable Γ] [Encodable Q]

def encodeBlock (p : Tile Γ Q × Tile Γ Q × Tile Γ Q × Tile Γ Q) : NeighborhoodEncoding.Square :=
  (Encodable.encode p.1, Encodable.encode p.2.1, Encodable.encode p.2.2.1, Encodable.encode p.2.2.2)

def blocks (ts : List (Tile Γ Q)) : Finset NeighborhoodEncoding.Square :=
  (rawBlocks ts).image encodeBlock

/-- The corner/edge rules really yield the predecessor-unique neighborhoods
needed by the existing four-edge compiler. -/
theorem blocks_nwUnique (symbols : List Γ) (states : List Q) (rows : List (Command Γ Q))
    (hf : Functional rows) : NeighborhoodEncoding.NwUnique (blocks (tiles symbols states rows)) := by
  intro p hp p' hp' hn hw hc
  obtain ⟨⟨a, b, c, d⟩, hm, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨⟨a', b', c', d'⟩, hm', rfl⟩ := Finset.mem_image.mp hp'
  have ha : a = a' := Encodable.encode_injective hn
  have hb : b = b' := Encodable.encode_injective hw
  have hc' : c = c' := Encodable.encode_injective hc
  subst a'; subst b'; subst c'
  obtain ⟨⟨_, _, _, hd⟩, hmatch⟩ := (mem_rawBlocks _ _ _ _ _).mp hm
  obtain ⟨⟨_, _, _, hd'⟩, hmatch'⟩ := (mem_rawBlocks _ _ _ _ _).mp hm'
  have he : d = d' := valid_deterministic hf (mem_tiles_valid _ _ _ hd)
    (mem_tiles_valid _ _ _ hd') (hmatch.1.trans hmatch'.1.symm)
    (hmatch.2.1.trans hmatch'.2.1.symm) (hmatch.2.2.trans hmatch'.2.2.symm)
  subst d'
  rfl

/-- An actual finite four-edge NW-deterministic Wang palette. Machine-only:
there is deliberately no claim that periodicity implies machine acceptance. -/
def compile (symbols : List Γ) (states : List Q) (rows : List (Command Γ Q))
    (hf : Functional rows) : PeriodicDomino.Wang.NwDeterministicTileSet :=
  NeighborhoodEncoding.compile (blocks (tiles symbols states rows)) (blocks_nwUnique symbols states rows hf)

theorem copy_block_mem (symbols : List Γ) (states : List Q) (rows : List (Command Γ Q))
    {a : Γ} (ha : a ∈ symbols) :
    encodeBlock (copy (Q := Q) a, copy a, copy a, copy a) ∈ blocks (tiles symbols states rows) := by
  apply Finset.mem_image.mpr
  refine ⟨_, (mem_rawBlocks _ _ _ _ _).mpr ?_, rfl⟩
  have hm : copy (Q := Q) a ∈ tiles symbols states rows := by
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨a, ha, rfl⟩
  exact ⟨⟨hm, hm, hm, hm⟩, rfl, rfl, rfl⟩

/-- Regression against a false reduction: without the scaffold even an empty
machine table admits a constant periodic alphabet tiling. -/
theorem machine_only_periodic (symbols : List Γ) (states : List Q) (rows : List (Command Γ Q))
    (hf : Functional rows) {a : Γ} (ha : a ∈ symbols) : PeriodicDomino.Wang.PDP (compile symbols states rows hf) := by
  apply (NeighborhoodEncoding.periodicModel_iff_pdp _ _).mp
  refine ⟨fun _ _ => Encodable.encode (copy (Q := Q) a), ?_, 1, 0, Or.inl (by decide), ?_⟩
  · intro x y
    exact copy_block_mem symbols states rows ha
  · intro x y
    rfl

end PeriodicDomino.Internal.HaltingToTiling.MachineTileAlphabet
