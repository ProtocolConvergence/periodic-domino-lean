module

/-
The actual A/B product alphabet of Mazoyer–Rapaport §4.2, its NW Wang
representation, finite repeatable board witnesses, and the proved corner
forcing consequence. BoardScaffoldSquares extends this to full square
extraction. BoardScaffoldForcing supplies A₁-based boundary occurrence;
BoardScaffoldBoards constructs all power-of-two boards. MachineBoardTiles and
MachineBoardForcing separately supply the finite overlay and torus soundness.
-/
public import PeriodicDomino.Internal.HaltingToTiling.BoardBorderForcing

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.BoardScaffold

abbrev Tile := RobinsonTiles.Tile × BoardBorderTiles.Tile

/-- A₁ is paired with B internal/NW tiles; A₂ is paired exactly with B SE tiles. -/
def Allowed (t : Tile) : Prop := RobinsonTiles.IsBoundary t.1 ↔ BoardBorderTiles.SEBorder t.2
instance (t : Tile) : Decidable (Allowed t) :=
  inferInstanceAs (Decidable ((40 ≤ t.1.val) ↔ BoardBorderTiles.SEBorder t.2))

def Matches (a b c d : Tile) : Prop :=
  Allowed a ∧ Allowed b ∧ Allowed c ∧ Allowed d ∧
    RobinsonTiles.Matches a.1 b.1 c.1 d.1 ∧ BoardBorderTiles.Matches a.2 b.2 c.2 d.2

instance (a b c d : Tile) : Decidable (Matches a b c d) := by
  unfold Matches BoardBorderTiles.Matches
  infer_instance

theorem matches_unique (a b c d d' : Tile) (h : Matches a b c d) (h' : Matches a b c d') : d = d' :=
  Prod.ext (RobinsonTiles.matches_unique _ _ _ _ _ h.2.2.2.2.1 h'.2.2.2.2.1)
    (BoardBorderTiles.matches_unique _ _ _ _ _ h.2.2.2.2.2 h'.2.2.2.2.2)

def encodeTile (t : Tile) : ℕ := Nat.pair t.1.val (BoardBorderTiles.code t.2).val

theorem encodeTile_injective : Function.Injective encodeTile := by
  intro a b h
  have hh := congrArg Nat.unpair h
  simp only [encodeTile, Nat.unpair_pair, Prod.mk.injEq] at hh
  exact Prod.ext (Fin.ext hh.1) (BoardBorderTiles.code_injective (Fin.ext hh.2))

/-- Keep the finite enumeration folded during elaboration; unfolding its
450^4 candidate list is unnecessary for the symbolic membership proof. -/
@[irreducible] def rawBlocks : Finset (Tile × Tile × Tile × Tile) :=
  Finset.univ.filter fun p => Matches p.1 p.2.1 p.2.2.1 p.2.2.2

private theorem mem_filter_univ {α : Type} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (p : α) : p ∈ Finset.univ.filter P ↔ P p := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_rawBlocks (p : Tile × Tile × Tile × Tile) :
    p ∈ rawBlocks ↔ Matches p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold rawBlocks
  exact mem_filter_univ _ p

def encodeBlock (p : Tile × Tile × Tile × Tile) : NeighborhoodEncoding.Square :=
  (encodeTile p.1, encodeTile p.2.1, encodeTile p.2.2.1, encodeTile p.2.2.2)

def blocks : Finset NeighborhoodEncoding.Square := rawBlocks.image encodeBlock

theorem blocks_nwUnique : NeighborhoodEncoding.NwUnique blocks := by
  intro p hp p' hp' hn hw hc
  obtain ⟨⟨a, b, c, d⟩, hm, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨⟨a', b', c', d'⟩, hm', rfl⟩ := Finset.mem_image.mp hp'
  have ha : a = a' := encodeTile_injective hn
  have hb : b = b' := encodeTile_injective hw
  have hc' : c = c' := encodeTile_injective hc
  subst a'; subst b'; subst c'
  have he := matches_unique a b c d d' ((mem_rawBlocks _).mp hm) ((mem_rawBlocks _).mp hm')
  subst d'
  rfl

/-- Actual finite four-edge NW scaffold tiles. This contains no machine layer
and is not yet an aperiodicity/board-forcing theorem. -/
def compile : PeriodicDomino.Wang.NwDeterministicTileSet := NeighborhoodEncoding.compile blocks blocks_nwUnique

def Toroidal {n : ℕ} [NeZero n] (g : Fin n → Fin n → Tile) : Prop :=
  (∀ x y, Allowed (g x y)) ∧ RobinsonTiles.Toroidal (fun x y => (g x y).1) ∧
    BoardBorderTiles.Toroidal (fun x y => (g x y).2)

def board2 (x y : Fin 2) : Tile := (RobinsonTiles.board2 x y, BoardBorderTiles.board x y)
def board4 (x y : Fin 4) : Tile := (RobinsonTiles.board4 x y, BoardBorderTiles.board x y)
def board8 (x y : Fin 8) : Tile := (RobinsonTiles.board8 x y, BoardBorderTiles.board x y)

theorem board2_toroidal : Toroidal board2 :=
  ⟨by decide, RobinsonTiles.board2_toroidal, BoardBorderTiles.board2_toroidal⟩
theorem board4_toroidal : Toroidal board4 :=
  ⟨by decide, RobinsonTiles.board4_toroidal, BoardBorderTiles.board4_toroidal⟩
set_option maxRecDepth 8192 in
theorem board8_toroidal : Toroidal board8 :=
  ⟨by decide, RobinsonTiles.board8_toroidal, BoardBorderTiles.board8_toroidal⟩

theorem toroidal_matches {n : ℕ} [NeZero n] {g : Fin n → Fin n → Tile} (h : Toroidal g)
    (x y : Fin n) : Matches (g x y) (g (x+1) y) (g x (y+1)) (g (x+1) (y+1)) :=
  ⟨h.1 _ _, h.1 _ _, h.1 _ _, h.1 _ _, h.2.1 _ _,
    (h.2.2 (x+1) y).2.1, (h.2.2 x (y+1)).1, (h.2.2 x y).2.2⟩

theorem boundary_forces_nw {n : ℕ} [NeZero n] {g : Fin n → Fin n → Tile} (h : Toroidal g)
    (hb : ∃ x y, RobinsonTiles.IsBoundary (g x y).1) : ∃ x y, (g x y).2 = .nw := by
  apply BoardBorderTiles.border_forces_nw h.2.2
  obtain ⟨x, y, hb⟩ := hb
  exact ⟨x, y, BoardBorderTiles.seBorder_not_internal _ ((h.1 x y).mp hb)⟩

/-- Isolate the A₁-only case. RobinsonAperiodicity excludes it separately;
this impossibility is not supplied by the B border rules alone. -/
theorem internal_projection {n : ℕ} [NeZero n] {g : Fin n → Fin n → Tile} (h : Toroidal g)
    (hc : ∀ x y, ¬ BoardBorderTiles.Corner (g x y).2) :
    ∀ x y, ¬ RobinsonTiles.IsBoundary (g x y).1 := by
  intro x y hb
  have hi := BoardBorderTiles.no_corner_implies_internal h.2.2 hc x y
  exact BoardBorderTiles.seBorder_not_internal _ ((h.1 x y).mp hb) hi

private def wrap2 (x : ℤ) : Fin 2 := ⟨(x % 2).toNat, by omega⟩

private theorem wrap2_succ (x : ℤ) : wrap2 (x + 1) = wrap2 x + 1 := by
  apply Fin.ext
  simp only [wrap2, Fin.val_add, Fin.val_one]
  omega

private theorem wrap2_period (x : ℤ) : wrap2 (x + 2) = wrap2 x := by
  apply Fin.ext
  simp only [wrap2]
  omega

/-- The small scaffold witness is an actual periodic plane tiling under the
original one-period-vector PDP, not just a drawing or an unverified search. -/
theorem scaffold_periodic : PeriodicDomino.Wang.PDP compile := by
  apply (NeighborhoodEncoding.periodicModel_iff_pdp blocks blocks_nwUnique).mp
  refine ⟨fun x y => encodeTile (board2 (wrap2 x) (wrap2 y)), ?_,
    2, 0, Or.inl (by decide), ?_⟩
  · intro x y
    have hh : encodeBlock (board2 (wrap2 x) (wrap2 y), board2 (wrap2 x + 1) (wrap2 y),
        board2 (wrap2 x) (wrap2 y + 1), board2 (wrap2 x + 1) (wrap2 y + 1)) ∈ blocks :=
      Finset.mem_image.mpr ⟨_, (mem_rawBlocks _).mpr (toroidal_matches board2_toroidal _ _), rfl⟩
    simpa only [NeighborhoodEncoding.square, encodeBlock, wrap2_succ] using hh
  · intro x y
    simp only [wrap2_period, Int.add_zero]

end PeriodicDomino.Internal.HaltingToTiling.BoardScaffold
