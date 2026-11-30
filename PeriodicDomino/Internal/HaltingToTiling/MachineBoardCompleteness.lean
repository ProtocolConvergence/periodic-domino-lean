module

/-
Source halting produces an actual H torus and hence a periodic tiling of the
original compiled family. The all-size scaffold witnesses are constructed,
not assumed. MachineBoardCorrectness closes the arbitrary compiled-PDP
converse; combined-map computability remains a separate obligation.
-/
public import PeriodicDomino.Internal.HaltingToTiling.BoardScaffoldBoards
public import PeriodicDomino.Internal.HaltingToTiling.MachineBoardPeriodicity
public import PeriodicDomino.Internal.HaltingToTiling.MachineBoardSource

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles.Normalized.Universal

private theorem scaffold_cast {m n : ℕ} [NeZero m] [NeZero n] (h : m = n)
    (ha : ∃ a : Fin n → Fin n → BoardScaffold.Tile, BoardScaffold.Toroidal a ∧
      ∀ x y, (a x y).2 = BoardBorderTiles.board x y) :
    ∃ a : Fin m → Fin m → BoardScaffold.Tile, BoardScaffold.Toroidal a ∧
      ∀ x y, (a x y).2 = BoardBorderTiles.board x y := by
  subst n; exact ha

/-- Actual finite torus completeness, using the proved power-of-two padding
and the newly constructed same-size scaffold. -/
theorem halts_torus (c : Nat.Partrec.Code) (hc : (c.eval 0).Dom) :
    ∃ k, ∃ g : Fin (k+2) → Fin (k+2) → SourceTile,
      Toroidal (codeToPalette c) .init (.clean .done) g := by
  classical
  obtain ⟨r, hs⟩ := (MachineTileSquares.Normalized.Universal.boardSize_code_correct c).mp hc
  have hp := hs.1
  have hr : 0 < r := by
    by_contra h
    have : r = 0 := by omega
    subst r
    simp [MachineTileSquares.boardSize] at hp
  have hn : 2 ≤ 2^r := by unfold MachineTileSquares.boardSize at hp; omega
  have he : MachineTileSquares.boardSize r + 2 = 2^r := Nat.sub_add_cancel hn
  obtain ⟨a, ha, hb⟩ :
      ∃ a : Fin (MachineTileSquares.boardSize r + 2) → Fin (MachineTileSquares.boardSize r + 2) →
          BoardScaffold.Tile, BoardScaffold.Toroidal a ∧
          ∀ x y, (a x y).2 = BoardBorderTiles.board x y := by
    exact scaffold_cast he (BoardScaffold.power_board_exists hr)
  obtain ⟨g, _, hg⟩ := MachineBoardOverlay.torus_of_square ha hb hs
  exact ⟨_, g, hg⟩

theorem halts_iff_torus (c : Nat.Partrec.Code) :
    (c.eval 0).Dom ↔ ∃ k, ∃ g : Fin (k+2) → Fin (k+2) → SourceTile,
      Toroidal (codeToPalette c) .init (.clean .done) g := by
  refine ⟨halts_torus c, ?_⟩
  rintro ⟨k, g, hg⟩
  exact torus_halts c hg

/-- Forward implication for the original one-nonzero-vector PDP predicate.
MachineBoardCorrectness adds the converse; MachineBoardComputability proves
computability of the exact family and packages the many-one reduction. -/
theorem halts_pdp (c : Nat.Partrec.Code) (hc : (c.eval 0).Dom) : PeriodicDomino.Wang.PDP (codeToTiles c) := by
  classical
  obtain ⟨k, g, hg⟩ := halts_torus c hc
  exact hg.pdp (MachineTileRows.Normalized.Universal.code_functional c) (code_palette_valid c)

end PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles.Normalized.Universal
