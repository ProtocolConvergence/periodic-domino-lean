module

/-
Repeat the constructed H torus under the original one-nonzero-period-vector
PDP predicate. This is the forward adapter, not compiled-PDP decoding.
-/
public import PeriodicDomino.Internal.HaltingToTiling.MachineBoardOverlay

@[expose] public section

set_option autoImplicit false
open scoped Fin.CommRing

namespace PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles

open MachineTiles

variable {Γ Q : Type} [Inhabited Γ] [DecidableEq Γ] [DecidableEq Q]
  [Encodable Γ] [Encodable Q]

/-- Direct periodic repetition of an actual torus, preserving all combined
neighborhoods. The exhibited period is (n,0), with n genuinely nonzero. -/
theorem Toroidal.pdp {rows : List (Command Γ Q)} (hf : Functional rows)
    {ts : List (MachineTileAlphabet.Tile Γ Q)}
    (hv : ∀ m ∈ ts, MachineTileAlphabet.Valid rows m) {initial final : Q}
    {n : ℕ} [NeZero n] {g : Fin n → Fin n → Tile Γ Q} (hg : Toroidal ts initial final g) :
    PeriodicDomino.Wang.PDP (compile hf hv default initial final) := by
  apply (NeighborhoodEncoding.periodicModel_iff_pdp _ _).mp
  refine ⟨fun x y => encodeTile (g (x : Fin n) (y : Fin n)), ?_,
    (n : ℤ), 0, Or.inl (by exact_mod_cast NeZero.ne n), ?_⟩
  · intro x y
    have hm : encodeBlock (g (x : Fin n) (y : Fin n), g ((x : Fin n)+1) (y : Fin n),
        g (x : Fin n) ((y : Fin n)+1), g ((x : Fin n)+1) ((y : Fin n)+1)) ∈
        blocks ts default initial final := by
      apply Finset.mem_image.mpr
      refine ⟨_, (mem_rawBlocks _ _ _ _ _ _ _ _).mpr ?_, rfl⟩
      exact ⟨⟨hg.1 _ _, hg.1 _ _, hg.1 _ _, hg.1 _ _⟩, hg.matches _ _⟩
    simpa only [NeighborhoodEncoding.square, encodeBlock, Int.cast_add, Int.cast_one] using hm
  · intro x y
    simp only [Int.cast_add, Int.cast_natCast, Fin.natCast_self, add_zero]

/-- A raw accepting square and a real same-size scaffold give an actual
periodic tiling of the compiled full overlay, not just finite local matching. -/
theorem pdp_of_square {rows : List (Command Γ Q)} (hf : Functional rows)
    {ts : List (MachineTileAlphabet.Tile Γ Q)}
    (hv : ∀ m ∈ ts, MachineTileAlphabet.Valid rows m) {initial final : Q} {k : ℕ}
    {a : Fin (k+2) → Fin (k+2) → BoardScaffold.Tile}
    (ha : BoardScaffold.Toroidal a) (hb : ∀ x y, (a x y).2 = BoardBorderTiles.board x y)
    (hs : MachineTileSquares.Square ts initial final k) :
    PeriodicDomino.Wang.PDP (compile hf hv default initial final) := by
  obtain ⟨g, _, hg⟩ := MachineBoardOverlay.torus_of_square ha hb hs
  exact hg.pdp hf hv

end PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles
