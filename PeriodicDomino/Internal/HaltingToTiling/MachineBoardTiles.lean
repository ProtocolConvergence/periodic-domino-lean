module

/-
The actual H overlay of Mazoyer–Rapaport Figures 14–16. Internal A/B tiles
carry one machine tile. Border tiles instead carry the eight fixed Figure 14
decorations: initial/final headed blank corners, plain blank side corners,
and absent corners at NE/SW. Absent corners are NOT blank symbols.

This finite alphabet does not assume all-size A boards or machine acceptance.
-/
public import PeriodicDomino.Internal.HaltingToTiling.BoardScaffold
public import PeriodicDomino.Internal.HaltingToTiling.MachineTileAlphabet

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles

open MachineTiles

variable {Γ Q : Type}

abbrev Tile (Γ Q : Type) := BoardScaffold.Tile × Option (MachineTileAlphabet.Tile Γ Q)

structure Data (Γ Q : Type) where
  nw : Option (Corner Γ Q)
  n : Option Q
  w : Option Q
  se : Option (Corner Γ Q)
  e : Option Q
  s : Option Q
  deriving DecidableEq

def lift (t : MachineTileAlphabet.Tile Γ Q) : Data Γ Q :=
  ⟨some t.1, t.2.1, t.2.2.1, some t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩

/-- The two internal cases are unused: Allowed requires an actual payload there.
Every border edge-state signal is empty; the B arrows remain a separate layer. -/
def border (blank : Γ) (initial final : Q) : BoardBorderTiles.Tile → Data Γ Q
  | .nw => ⟨none, none, none, some (blank, some initial), none, none⟩
  | .north | .west => ⟨none, none, none, some (blank, none), none, none⟩
  | .se => ⟨some (blank, some final), none, none, none, none, none⟩
  | .south | .east => ⟨some (blank, none), none, none, none, none, none⟩
  | .ne | .sw | .up | .down => ⟨none, none, none, none, none, none⟩

def data (blank : Γ) (initial final : Q) (t : Tile Γ Q) : Data Γ Q :=
  match t.2 with
  | none => border blank initial final t.1.2
  | some m => lift m

def Allowed (ts : List (MachineTileAlphabet.Tile Γ Q)) (t : Tile Γ Q) : Prop :=
  BoardScaffold.Allowed t.1 ∧ match t.2 with
    | none => ¬ BoardBorderTiles.Internal t.1.2
    | some m => BoardBorderTiles.Internal t.1.2 ∧ m ∈ ts

def Matches (blank : Γ) (initial final : Q) (a b c d : Tile Γ Q) : Prop :=
  BoardScaffold.Matches a.1 b.1 c.1 d.1 ∧
    (data blank initial final d).nw = (data blank initial final a).se ∧
    (data blank initial final d).n = (data blank initial final b).s ∧
    (data blank initial final d).w = (data blank initial final c).e

/-- Internal squares contain genuine finite-palette tiles, not stored runs. -/
theorem internal_payload {ts : List (MachineTileAlphabet.Tile Γ Q)} {t : Tile Γ Q}
    (ht : Allowed ts t) (hi : BoardBorderTiles.Internal t.1.2) :
    ∃ m, t.2 = some m ∧ m ∈ ts := by
  rcases t with ⟨ab, _ | m⟩
  · exact False.elim (ht.2 hi)
  · exact ⟨m, rfl, ht.2.2⟩

theorem border_payload {ts : List (MachineTileAlphabet.Tile Γ Q)} {t : Tile Γ Q}
    (ht : Allowed ts t) (hi : ¬ BoardBorderTiles.Internal t.1.2) : t.2 = none := by
  rcases t with ⟨ab, _ | m⟩
  · rfl
  · exact False.elim (hi ht.2.1)

theorem data_deterministic {rows : List (Command Γ Q)} (hf : Functional rows)
    {ts : List (MachineTileAlphabet.Tile Γ Q)}
    (hv : ∀ m ∈ ts, MachineTileAlphabet.Valid rows m)
    (blank : Γ) (initial final : Q) {t u : Tile Γ Q}
    (ht : Allowed ts t) (hu : Allowed ts u) (hab : t.1 = u.1)
    (hc : (data blank initial final t).nw = (data blank initial final u).nw)
    (hn : (data blank initial final t).n = (data blank initial final u).n)
    (hw : (data blank initial final t).w = (data blank initial final u).w) : t = u := by
  rcases t with ⟨ab, t⟩; rcases u with ⟨ab', u⟩
  dsimp at hab; subst ab'
  cases t with
  | none =>
    cases u with
    | none => rfl
    | some u => exact False.elim (ht.2 hu.2.1)
  | some t =>
    cases u with
    | none => exact False.elim (hu.2 ht.2.1)
    | some u =>
      have h := MachineTileAlphabet.valid_deterministic hf (hv t ht.2.2) (hv u hu.2.2)
        (Option.some.inj hc) hn hw
      subst u; rfl

theorem matches_unique {rows : List (Command Γ Q)} (hf : Functional rows)
    {ts : List (MachineTileAlphabet.Tile Γ Q)}
    (hv : ∀ m ∈ ts, MachineTileAlphabet.Valid rows m)
    (blank : Γ) (initial final : Q) {a b c d d' : Tile Γ Q}
    (hd : Allowed ts d) (hd' : Allowed ts d')
    (h : Matches blank initial final a b c d) (h' : Matches blank initial final a b c d') :
    d = d' :=
  data_deterministic hf hv blank initial final hd hd'
    (BoardScaffold.matches_unique _ _ _ _ _ h.1 h'.1)
    (h.2.1.trans h'.2.1.symm) (h.2.2.1.trans h'.2.2.1.symm)
    (h.2.2.2.trans h'.2.2.2.symm)

variable [DecidableEq Γ] [DecidableEq Q]

instance (ts : List (MachineTileAlphabet.Tile Γ Q)) (t : Tile Γ Q) : Decidable (Allowed ts t) := by
  unfold Allowed; cases t.2 <;> infer_instance

instance (blank : Γ) (initial final : Q) (a b c d : Tile Γ Q) :
    Decidable (Matches blank initial final a b c d) := by
  unfold Matches; infer_instance

set_option synthInstance.maxSize 512
set_option maxRecDepth 2048

/-- Finite enumeration of the restricted product, including all eight borders. -/
@[irreducible] def tiles (ts : List (MachineTileAlphabet.Tile Γ Q)) : Finset (Tile Γ Q) :=
  (Finset.univ ×ˢ (insert none (ts.toFinset.image some))).filter (Allowed ts)

private theorem mem_product_filter {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (s : Finset β) (p : α × β → Prop) [DecidablePred p] (t : α × β) :
    t ∈ (Finset.univ ×ˢ s).filter p ↔ t.2 ∈ s ∧ p t := by simp

theorem mem_tiles (ts : List (MachineTileAlphabet.Tile Γ Q)) (t : Tile Γ Q) :
    t ∈ tiles ts ↔ Allowed ts t := by
  unfold tiles
  rw [mem_product_filter]
  constructor
  · exact And.right
  · intro ht
    refine ⟨?_, ht⟩
    cases hp : t.2 with
    | none => simp
    | some m =>
      simp only [Allowed, hp] at ht
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m, List.mem_toFinset.mpr ht.2.2, rfl⟩)

@[irreducible] def rawBlocks (ts : List (MachineTileAlphabet.Tile Γ Q))
    (blank : Γ) (initial final : Q) : Finset (Tile Γ Q × Tile Γ Q × Tile Γ Q × Tile Γ Q) :=
  (tiles ts ×ˢ (tiles ts ×ˢ (tiles ts ×ˢ tiles ts))).filter
    fun p => Matches blank initial final p.1 p.2.1 p.2.2.1 p.2.2.2

theorem mem_rawBlocks (ts : List (MachineTileAlphabet.Tile Γ Q))
    (blank : Γ) (initial final : Q) (a b c d : Tile Γ Q) :
    (a, b, c, d) ∈ rawBlocks ts blank initial final ↔
      (Allowed ts a ∧ Allowed ts b ∧ Allowed ts c ∧ Allowed ts d) ∧
        Matches blank initial final a b c d := by
  simp [rawBlocks, mem_tiles, and_assoc]

variable [Encodable Γ] [Encodable Q]

def encodeTile (t : Tile Γ Q) : ℕ := Nat.pair (BoardScaffold.encodeTile t.1) (Encodable.encode t.2)

omit [DecidableEq Γ] [DecidableEq Q] in
theorem encodeTile_injective : Function.Injective (encodeTile (Γ := Γ) (Q := Q)) := by
  intro t u h
  have hh := congrArg Nat.unpair h
  simp only [encodeTile, Nat.unpair_pair, Prod.mk.injEq] at hh
  exact Prod.ext (BoardScaffold.encodeTile_injective hh.1) (Encodable.encode_injective hh.2)

def encodeBlock (p : Tile Γ Q × Tile Γ Q × Tile Γ Q × Tile Γ Q) : NeighborhoodEncoding.Square :=
  (encodeTile p.1, encodeTile p.2.1, encodeTile p.2.2.1, encodeTile p.2.2.2)

def blocks (ts : List (MachineTileAlphabet.Tile Γ Q)) (blank : Γ) (initial final : Q) :
    Finset NeighborhoodEncoding.Square := (rawBlocks ts blank initial final).image encodeBlock

theorem blocks_nwUnique {rows : List (Command Γ Q)} (hf : Functional rows)
    {ts : List (MachineTileAlphabet.Tile Γ Q)}
    (hv : ∀ m ∈ ts, MachineTileAlphabet.Valid rows m) (blank : Γ) (initial final : Q) :
    NeighborhoodEncoding.NwUnique (blocks ts blank initial final) := by
  intro p hp p' hp' hn hw hc
  obtain ⟨⟨a, b, c, d⟩, hm, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨⟨a', b', c', d'⟩, hm', rfl⟩ := Finset.mem_image.mp hp'
  have ha : a = a' := encodeTile_injective hn
  have hb : b = b' := encodeTile_injective hw
  have hc' : c = c' := encodeTile_injective hc
  subst a'; subst b'; subst c'
  obtain ⟨⟨_, _, _, hd⟩, hm⟩ := (mem_rawBlocks _ _ _ _ _ _ _ _).mp hm
  obtain ⟨⟨_, _, _, hd'⟩, hm'⟩ := (mem_rawBlocks _ _ _ _ _ _ _ _).mp hm'
  have he := matches_unique hf hv blank initial final hd hd' hm hm'
  subst d'; rfl

/-- Actual finite four-edge NW tiles for the full overlay. No periodic-tiling
correctness or all-size board existence is assumed by this definition. -/
def compile {rows : List (Command Γ Q)} (hf : Functional rows)
    {ts : List (MachineTileAlphabet.Tile Γ Q)}
    (hv : ∀ m ∈ ts, MachineTileAlphabet.Valid rows m) (blank : Γ) (initial final : Q) :
    PeriodicDomino.Wang.NwDeterministicTileSet :=
  NeighborhoodEncoding.compile (blocks ts blank initial final) (blocks_nwUnique hf hv blank initial final)

end PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles
