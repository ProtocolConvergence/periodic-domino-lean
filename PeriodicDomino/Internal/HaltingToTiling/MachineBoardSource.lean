module

/-
Construct the NW-deterministic Wang tile set for a program and recover a
halting computation from a torus of its machine-board tiles.
-/
public import PeriodicDomino.Internal.HaltingToTiling.MachineBoardForcing
public import PeriodicDomino.Internal.HaltingToTiling.MachineTileComputability

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles.Normalized.Universal

open UniversalMachine TapeCleanup QuiescentNormalization MachineTileFinitePatches

abbrev SourceTile := Tile (Cell Alphabet) (State (BlankInitializer.State Alphabet Control))

noncomputable abbrev codeToPalette := MachineTileSquares.Normalized.Universal.codeToPalette

theorem code_palette_valid (c : Nat.Partrec.Code) :
    ∀ m ∈ codeToPalette c, MachineTileAlphabet.Valid (NormalizedTables.Universal.codeToTable c) m :=
  fun _ hm => MachineTileAlphabet.mem_tiles_valid _ _ _ hm

/-- A concrete finite NW Wang family, not a supplied undecidability interface. -/
noncomputable def codeToTiles (c : Nat.Partrec.Code) : PeriodicDomino.Wang.NwDeterministicTileSet := by
  classical
  exact compile (MachineTileRows.Normalized.Universal.code_functional c) (code_palette_valid c)
    default .init (.clean .done)

theorem torus_halts (c : Nat.Partrec.Code) {n : ℕ} [NeZero n]
    {g : Fin n → Fin n → SourceTile}
    (hg : Toroidal (codeToPalette c) .init (.clean .done) g) : (c.eval 0).Dom :=
  (NormalizedTables.Universal.code_correct c).mpr
    (accepts MachineTileFinitePatches.Normalized.Universal.symbols
      MachineTileFinitePatches.Normalized.Universal.mem_symbols
      (MachineTileRows.Normalized.Universal.code_functional c) hg)

end PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles.Normalized.Universal
