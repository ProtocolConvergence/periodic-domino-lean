module

public import PeriodicDomino.Internal.Rules
public import PeriodicDomino.Basic

@[expose] public section

open PeriodicDomino.Internal

set_option autoImplicit false

namespace PeriodicDomino.Wang
open PeriodicDomino.Internal

/-- A tile set in which the north and west colors determine at most one tile. -/
structure NwDeterministicTileSet where
  tiles : Finset Tile
  nw_deterministic : ∀ n w,
    (tiles.filter fun t => t.N = n ∧ t.W = w).card ≤ 1

/-- The Periodic Domino Problem for NW-deterministic Wang tile sets.

Here `f` only records one nonzero period vector.  For Wang shifts of finite
type this is equivalent to the more familiar existence of two linearly
independent periods: a singly periodic tiling induces a finite one-dimensional
constraint system along a transverse direction, whose repeated state supplies
a second period. The encoder applies the matched-row-ray criterion (after transposing if needed)
to obtain its finite source rectangle. -/
def PDP (ts : NwDeterministicTileSet) : Prop :=
  ∃ (f : ℤ → ℤ → Tile),
    (∀ x y, (f x y).E = (f (x+1) y).W) ∧
    (∀ x y, (f x y).S = (f x (y+1)).N) ∧
    (∀ x y, f x y ∈ ts.tiles) ∧
    (∃ (dx dy : ℤ), (dx ≠ 0 ∨ dy ≠ 0) ∧ ∀ x y, f (x+dx) (y+dy) = f x y)

/-!
## Three-color action tiles

For an original tile drawn as

```text
      N
  W       E
      S
```

`reduction.smt2` uses the following nine standard action tiles:

```text
(W_H,N_V,S_E)   (S_E,HH,E_HH)   (E_HH,$,E_H)
(VV,S_E,S_VV)   (S_VV,E_HH,#)   (#,E_H,VV)
($,S_VV,S_V)    (S_V,#,HH)      (HH,VV,$)
```

and their transposes.  Color constructors are tagged so unrelated roles and
colors cannot alias when encoded as natural-number genomes.  The same `edgeH`
tag is used for `W_H` and `E_H`, and the same `edgeV` tag for `N_V` and `S_V`;
this is what preserves source-tile edge matching across adjacent macro tiles.
-/

/-- Tagged colors used by the action-tile encoding. -/
inductive ActionColor
  | edgeH (color : ℕ)
  | edgeV (color : ℕ)
  | southEast (south east : ℕ)
  | eastHH (color : ℕ)
  | southVV (color : ℕ)
  | horizontal
  | vertical
  | cross
  | dollar
  deriving DecidableEq

/-- Cantor pairing, used only to give paired edge colors a computable code. -/
def cantorPair (a b : ℕ) : ℕ :=
  (a + b) * (a + b + 1) / 2 + b

/-- Inject role-tagged action colors into the natural-number genome space.
The low four bits are a constructor tag; genome zero remains unused. -/
def ActionColor.toGenome : ActionColor → Genome
  | .edgeH c => 16 * c + 1
  | .edgeV c => 16 * c + 2
  | .southEast s e => 16 * cantorPair s e + 3
  | .eastHH c => 16 * c + 4
  | .southVV c => 16 * c + 5
  | .horizontal => 6
  | .vertical => 7
  | .cross => 8
  | .dollar => 9

/-- One action tile at a position in its 3×3 macro tile. -/
structure BlockTile where
  row : Fin 3
  col : Fin 3
  colorW : ActionColor
  colorN : ActionColor
  colorSE : ActionColor
  mirrored : Bool
  deriving DecidableEq

/-- The exact nine action tiles for one Wang tile, together with their nine
transposes.  Transposition swaps both the parent colors and the macro-tile
coordinates. -/
def blockTiles (tile : Tile) : Finset BlockTile :=
  let standard : Finset BlockTile :=
    ({ { row := 0, col := 0, colorW := .edgeH tile.W,
         colorN := .edgeV tile.N,
         colorSE := .southEast tile.S tile.E, mirrored := false },
       { row := 0, col := 1, colorW := .southEast tile.S tile.E,
         colorN := .horizontal,
         colorSE := .eastHH tile.E, mirrored := false },
       { row := 0, col := 2, colorW := .eastHH tile.E,
         colorN := .dollar,
         colorSE := .edgeH tile.E, mirrored := false },
       { row := 1, col := 0, colorW := .vertical,
         colorN := .southEast tile.S tile.E,
         colorSE := .southVV tile.S, mirrored := false },
       { row := 1, col := 1, colorW := .southVV tile.S,
         colorN := .eastHH tile.E,
         colorSE := .cross, mirrored := false },
       { row := 1, col := 2, colorW := .cross,
         colorN := .edgeH tile.E,
         colorSE := .vertical, mirrored := false },
       { row := 2, col := 0, colorW := .dollar,
         colorN := .southVV tile.S,
         colorSE := .edgeV tile.S, mirrored := false },
       { row := 2, col := 1, colorW := .edgeV tile.S,
         colorN := .cross,
         colorSE := .horizontal, mirrored := false },
       { row := 2, col := 2, colorW := .horizontal,
         colorN := .vertical,
         colorSE := .dollar, mirrored := false } } : Finset BlockTile)
  let mirrored : Finset BlockTile :=
    standard.image fun t => {
      row := t.col
      col := t.row
      colorW := t.colorN
      colorN := t.colorW
      colorSE := t.colorSE
      mirrored := true
    }
  standard ∪ mirrored

/-- All genomes occurring in a finite spawning relation. -/
def genomesOfXi (ξ : Xi) : Finset Genome :=
  (ξ.image fun (left, _, _) => left) ∪
    (ξ.image fun (_, right, _) => right) ∪
      (ξ.image fun (_, _, child) => child)

/-- Convert an NW-deterministic Wang tile set to its finite CircLife action
system.  The spawning relation is the union of the 18 exact action triples for
each source tile. -/
def tileSetToCirclife (ts : NwDeterministicTileSet) : Problem :=
  let actionTiles := ts.tiles.biUnion blockTiles
  let ξ : Xi := actionTiles.image fun tile =>
    (tile.colorW.toGenome, tile.colorN.toGenome, tile.colorSE.toGenome)
  { genomes := genomesOfXi ξ
    xi := ξ }

/-- Cantor diagonals occupy disjoint intervals. -/
theorem cantorPair_sum_le {a b c d : ℕ}
    (h : cantorPair a b = cantorPair c d) : a + b ≤ c + d := by
  unfold cantorPair at h
  have hdiv₁ := Nat.mod_add_div ((a+b)*(a+b+1)) 2
  have hdiv₂ := Nat.mod_add_div ((c+d)*(c+d+1)) 2
  have hmod₁ := Nat.mod_lt ((a+b)*(a+b+1)) (by omega : 0 < 2)
  have hmod₂ := Nat.mod_lt ((c+d)*(c+d+1)) (by omega : 0 < 2)
  by_contra hn
  have hgap : c+d+1 ≤ a+b := by omega
  have hprod : (c+d+1)*(c+d+2) ≤ (a+b)*(a+b+1) :=
    Nat.mul_le_mul hgap (by omega)
  have hbound : (a+b)*(a+b+1) + 2*b ≤ (c+d)*(c+d+1) + 2*d + 1 := by omega
  nlinarith only [hprod, hbound]

/-- The paired south/east payload loses neither source color. -/
theorem cantorPair_injective {a b c d : ℕ}
    (h : cantorPair a b = cantorPair c d) : a = c ∧ b = d := by
  have hs := Nat.le_antisymm (cantorPair_sum_le h) (cantorPair_sum_le h.symm)
  unfold cantorPair at h
  rw [hs] at h
  constructor <;> omega

/-- Distinct roles and distinct edge payloads have distinct genome codes. -/
theorem ActionColor.toGenome_injective : Function.Injective ActionColor.toGenome := by
  intro a b h
  cases a <;> cases b <;> simp only [ActionColor.toGenome, Genome] at h
  all_goals try simp only [ActionColor.edgeH.injEq, ActionColor.edgeV.injEq,
    ActionColor.southEast.injEq, ActionColor.eastHH.injEq, ActionColor.southVV.injEq]
  all_goals try omega
  case southEast.southEast s e s' e' =>
    exact cantorPair_injective (by omega : cantorPair s e = cantorPair s' e')

/-- Genome zero is reserved, not an encoded action color. -/
theorem ActionColor.toGenome_pos (a : ActionColor) : 0 < a.toGenome := by
  cases a <;> simp [ActionColor.toGenome]

/-- The advertised alphabet contains every parent and child of every action. -/
theorem tileSetToCirclife_wellFormed (ts : NwDeterministicTileSet) :
    (tileSetToCirclife ts).wellFormed := by
  intro a b c h
  exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(a,b,c), h, rfl⟩)),
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(a,b,c), h, rfl⟩)),
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a,b,c), h, rfl⟩)⟩

/-- Forget payloads but retain the three roles of an actual spawning rule.
The nine disjuncts are exactly the nine rows of `tile_form` in reduction.smt2. -/
def StandardRoles (a b c : ℕ) : Prop :=
  (a = 1 ∧ b = 2 ∧ c = 3) ∨
  (a = 3 ∧ b = 6 ∧ c = 4) ∨
  (a = 4 ∧ b = 9 ∧ c = 1) ∨
  (a = 7 ∧ b = 3 ∧ c = 5) ∨
  (a = 5 ∧ b = 4 ∧ c = 8) ∨
  (a = 8 ∧ b = 1 ∧ c = 7) ∨
  (a = 9 ∧ b = 5 ∧ c = 2) ∨
  (a = 2 ∧ b = 8 ∧ c = 6) ∨
  (a = 6 ∧ b = 7 ∧ c = 9)

def ActionRoles (a b c : ℕ) : Prop := StandardRoles a b c ∨ StandardRoles b a c

/-- Every concrete encoded rule has one of the eighteen audited role triples. -/
theorem xi_actionRoles (ts : NwDeterministicTileSet) {a b c : Genome}
    (h : (a,b,c) ∈ (tileSetToCirclife ts).xi) :
    ActionRoles (a % 16) (b % 16) (c % 16) := by
  obtain ⟨bt, hbt, heq⟩ := Finset.mem_image.mp h
  obtain ⟨t, _, hbt⟩ := Finset.mem_biUnion.mp hbt
  cases heq
  simp only [blockTiles, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, exists_eq_or_imp, exists_eq_left] at hbt
  rcases hbt with hbt | hbt
  all_goals rcases hbt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [ActionRoles, StandardRoles, ActionColor.toGenome, Nat.add_mod]

/-- Physical parent-order symmetry preserves the same role classification. -/
theorem children_actionRoles (ts : NwDeterministicTileSet) {a b c : Genome}
    (h : c ∈ children (tileSetToCirclife ts).xi a b) :
    ActionRoles (a % 16) (b % 16) (c % 16) := by
  obtain ⟨⟨x,y,z⟩, hfiltered, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hrule, hparents⟩ := Finset.mem_filter.mp hfiltered
  have hr := xi_actionRoles ts hrule
  rcases hparents with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hr
  · exact hr.elim Or.inr Or.inl

/-- At the role level no child can spawn with either of its parents. -/
theorem ActionRoles.noParent {a b c d : ℕ} (h : ActionRoles a b c) :
    ¬ ActionRoles a c d ∧ ¬ ActionRoles c b d := by
  simp only [ActionRoles, StandardRoles] at *
  rcases h with h | h
  all_goals rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals simp

/-- The no-parent restriction holds independently of the source tile payloads. -/
theorem tileSetToCirclife_noParentSpawn (ts : NwDeterministicTileSet) :
    (tileSetToCirclife ts).noParentSpawn := by
  intro a b c hc
  have hr := children_actionRoles ts hc
  constructor
  · rintro ⟨d, hd⟩
    exact (hr.noParent).1 (children_actionRoles ts hd)
  · rintro ⟨d, hd⟩
    exact (hr.noParent).2 (children_actionRoles ts hd)

/-- A grandchild's role cannot form an action with its grandparent's role. -/
theorem ActionRoles.noGrandparent {g q p o c d : ℕ}
    (hp : ActionRoles g q p) (hc : ActionRoles p o c) : ¬ ActionRoles g c d := by
  simp only [ActionRoles, StandardRoles] at hp
  rcases hp with hp | hp
  all_goals rcases hp with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals simp_all [ActionRoles, StandardRoles]
  all_goals omega

/-- The encoding satisfies the grandparent restriction for arbitrary payloads. -/
theorem tileSetToCirclife_noGrandparentSpawn (ts : NwDeterministicTileSet) :
    (tileSetToCirclife ts).noGrandparentSpawn := by
  intro g q p o c hp hc
  rintro ⟨d, hd⟩
  exact (children_actionRoles ts hp).noGrandparent
    (children_actionRoles ts hc) (children_actionRoles ts hd)

set_option maxHeartbeats 1000000 in
/-- Transposing an encoded block tile supplies the reverse stored action. -/
theorem blockTiles_transpose_action (t : Tile) (bt : BlockTile)
    (hbt : bt ∈ blockTiles t) :
    (bt.colorN.toGenome, bt.colorW.toGenome, bt.colorSE.toGenome) ∈
      (blockTiles t).image (fun b =>
        (b.colorW.toGenome, b.colorN.toGenome, b.colorSE.toGenome)) := by
  simp only [blockTiles, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, exists_eq_or_imp, exists_eq_left] at hbt
  rcases hbt with hbt | hbt
  all_goals rcases hbt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [blockTiles]

/-- Both parent orders are actually stored, not just identified by `children`. -/
theorem tileSetToCirclife_commutative (ts : NwDeterministicTileSet) :
    (tileSetToCirclife ts).commutative := by
  intro a b c h
  obtain ⟨bt, hbt, heq⟩ := Finset.mem_image.mp h
  obtain ⟨t, ht, hbt⟩ := Finset.mem_biUnion.mp hbt
  cases heq
  obtain ⟨bt', hbt', heq'⟩ := Finset.mem_image.mp (blockTiles_transpose_action t bt hbt)
  exact Finset.mem_image.mpr ⟨bt', Finset.mem_biUnion.mpr ⟨t, ht, hbt'⟩, heq'⟩

/-- The NW-determinism field really determines the entire source tile. -/
theorem NwDeterministicTileSet.eq_of_nw (ts : NwDeterministicTileSet)
    {t u : Tile} (ht : t ∈ ts.tiles) (hu : u ∈ ts.tiles)
    (hn : t.N = u.N) (hw : t.W = u.W) : t = u := by
  apply Finset.card_le_one.mp (ts.nw_deterministic t.N t.W)
  · simp [ht]
  · simp [hu, hn, hw]

/-- Equal ordered parents of encoded actions force equal children. -/
theorem blockTiles_child_unique (ts : NwDeterministicTileSet)
    {t u : Tile} (ht : t ∈ ts.tiles) (hu : u ∈ ts.tiles)
    {bt bu : BlockTile} (hbt : bt ∈ blockTiles t) (hbu : bu ∈ blockTiles u)
    (hw : bt.colorW = bu.colorW) (hn : bt.colorN = bu.colorN) :
    bt.colorSE = bu.colorSE := by
  have htu := ts.eq_of_nw ht hu
  simp only [blockTiles, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, exists_eq_or_imp, exists_eq_left] at hbt hbu
  rcases hbt with hbt | hbt
  all_goals rcases hbt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases hbu with hbu | hbu
  all_goals rcases hbu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp_all

/-- For the mirrored encoding, physical children are precisely stored rules. -/
theorem mem_children_iff_xi (ts : NwDeterministicTileSet) (a b c : Genome) :
    c ∈ children (tileSetToCirclife ts).xi a b ↔
      (a,b,c) ∈ (tileSetToCirclife ts).xi := by
  constructor
  · intro h
    obtain ⟨⟨x,y,z⟩, hfiltered, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hrule, hparents⟩ := Finset.mem_filter.mp hfiltered
    rcases hparents with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hrule
    · exact tileSetToCirclife_commutative ts _ _ _ hrule
  · intro h
    exact Finset.mem_image.mpr ⟨(a,b,c), Finset.mem_filter.mpr ⟨h, Or.inl ⟨rfl,rfl⟩⟩, rfl⟩

/-- The full numeric spawning relation inherits NW-determinism. -/
theorem tileSetToCirclife_deterministic (ts : NwDeterministicTileSet) :
    (tileSetToCirclife ts).deterministic := by
  intro a b c d hc hd
  obtain ⟨bt, hbt, heq⟩ := Finset.mem_image.mp ((mem_children_iff_xi ts a b c).mp hc)
  obtain ⟨t, ht, hbt⟩ := Finset.mem_biUnion.mp hbt
  obtain ⟨bu, hbu, heq'⟩ := Finset.mem_image.mp ((mem_children_iff_xi ts a b d).mp hd)
  obtain ⟨u, hu, hbu⟩ := Finset.mem_biUnion.mp hbu
  cases heq
  simp only [Prod.mk.injEq] at heq'
  have hcolor := blockTiles_child_unique ts ht hu hbt hbu
    (ActionColor.toGenome_injective heq'.1.symm)
    (ActionColor.toGenome_injective heq'.2.1.symm)
  rw [hcolor]
  exact heq'.2.2

/-- The first action of a macro tile records all four source edge colors. -/
def Tile.seedAction (t : Tile) : Genome × Genome × Genome :=
  (ActionColor.toGenome (.edgeH t.W), ActionColor.toGenome (.edgeV t.N),
    ActionColor.toGenome (.southEast t.S t.E))

/-- Equality of seed actions recovers N, E, S, and W, not merely two edges. -/
theorem Tile.seedAction_injective : Function.Injective Tile.seedAction := by
  intro t u h
  have hp := Prod.mk.inj h
  have hw := ActionColor.toGenome_injective hp.1
  have hn := ActionColor.toGenome_injective (Prod.mk.inj hp.2).1
  have hse := ActionColor.toGenome_injective (Prod.mk.inj hp.2).2
  cases t
  cases u
  simp only [ActionColor.edgeH.injEq] at hw
  simp only [ActionColor.edgeV.injEq] at hn
  simp only [ActionColor.southEast.injEq] at hse
  obtain ⟨hs, he⟩ := hse
  subst_vars
  rfl

/-- Each source tile's information-bearing action is actually included. -/
theorem Tile.seedAction_mem (ts : NwDeterministicTileSet) {t : Tile}
    (ht : t ∈ ts.tiles) : t.seedAction ∈ (tileSetToCirclife ts).xi := by
  apply Finset.mem_image.mpr
  refine ⟨{ row := 0, col := 0, colorW := .edgeH t.W,
            colorN := .edgeV t.N, colorSE := .southEast t.S t.E,
            mirrored := false }, ?_, rfl⟩
  apply Finset.mem_biUnion.mpr
  exact ⟨t, ht, by simp [blockTiles]⟩

end PeriodicDomino.Wang
