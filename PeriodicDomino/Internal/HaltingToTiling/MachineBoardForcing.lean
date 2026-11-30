module

/-
Every actual H torus contains a positive-area initialized/accepting machine
square. The A/B projection locates the window; its original machine payloads
are retained. MachineBoardDecoding supplies the compiled-PDP converse;
MachineBoardCompleteness supplies the all-size forward construction.
-/
public import PeriodicDomino.Internal.HaltingToTiling.MachineBoardSquares
public import PeriodicDomino.Internal.HaltingToTiling.BoardScaffoldForcing

@[expose] public section

set_option autoImplicit false
open scoped Fin.CommRing

namespace PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles

variable {Γ Q : Type} [Inhabited Γ] {n : ℕ} [NeZero n]

def Toroidal (ts : List (MachineTileAlphabet.Tile Γ Q)) (initial final : Q)
    (g : Fin n → Fin n → Tile Γ Q) : Prop :=
  (∀ x y, Allowed ts (g x y)) ∧ BoardScaffold.Toroidal (fun x y => (g x y).1) ∧
    ∀ x y,
      (data default initial final (g (x+1) y)).w = (data default initial final (g x y)).e ∧
      (data default initial final (g x (y+1))).n = (data default initial final (g x y)).s ∧
      (data default initial final (g (x+1) (y+1))).nw = (data default initial final (g x y)).se

theorem Toroidal.matches {ts : List (MachineTileAlphabet.Tile Γ Q)} {initial final : Q}
    {g : Fin n → Fin n → Tile Γ Q} (hg : Toroidal ts initial final g) (x y : Fin n) :
    Matches default initial final (g x y) (g (x+1) y) (g x (y+1)) (g (x+1) (y+1)) :=
  ⟨BoardScaffold.toroidal_matches hg.2.1 x y, (hg.2.2 x y).2.2,
    (hg.2.2 (x+1) y).2.1, (hg.2.2 x (y+1)).1⟩

/-- The window is the actual original array, including its machine layer;
no occurrence is transported through a change of configuration. -/
def Toroidal.board {ts : List (MachineTileAlphabet.Tile Γ Q)} {initial final : Q}
    {g : Fin n → Fin n → Tile Γ Q} (hg : Toroidal ts initial final g)
    (x y : Fin n) {k : ℕ}
    (hb : ∀ u v : Fin (k+2),
      (BoardScaffold.patch (fun a b => (g a b).1) x y u v).2 = BoardBorderTiles.board u v) :
    Board ts initial final k where
  tile u v := g (x + (u : Fin n)) (y + (v : Fin n))
  allowed _ _ _ _ := hg.1 _ _
  shape u v hu hv := hb ⟨u, by omega⟩ ⟨v, by omega⟩
  horizontal u v _ _ := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using (hg.2.2 (x + (u : Fin n)) (y + (v : Fin n))).1
  vertical u v _ _ := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using (hg.2.2 (x + (u : Fin n)) (y + (v : Fin n))).2.1
  diagonal u v _ _ := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using (hg.2.2 (x + (u : Fin n)) (y + (v : Fin n))).2.2

theorem Toroidal.square_exists {ts : List (MachineTileAlphabet.Tile Γ Q)} {initial final : Q}
    {g : Fin n → Fin n → Tile Γ Q} (hg : Toroidal ts initial final g) (hne : initial ≠ final) :
    ∃ k, MachineTileSquares.Square ts initial final k := by
  obtain ⟨x, y, p, hp, _, hb, _⟩ := hg.2.1.square_exists
  cases p with
  | zero => omega
  | succ k =>
    let b : Board ts initial final k := hg.board x y hb
    have hk : 0 < k := by
      by_contra hn
      have hz : k = 0 := by omega
      subst k
      exact hne b.zero_endpoints
    exact ⟨k, b.square hk⟩

namespace Normalized

open TapeCleanup QuiescentNormalization MachineTileFinitePatches

/-- Compose the new geometric extraction with the already-proved raw square
semantics. There is no second machine decoder in the overlay construction. -/
theorem accepts {Γ' Q' : Type} (symbols : List (Cell Γ')) (hall : ∀ a, a ∈ symbols)
    {rows : List (NormalizedTables.Row Γ' Q')} (hf : MachineTiles.Functional rows)
    {g : Fin n → Fin n → Tile (Cell Γ') (State Q')}
    (hg : Toroidal (palette symbols rows) .init (.clean .done) g) : NormalizedTables.Accepts rows := by
  obtain ⟨k, hk⟩ := hg.square_exists (by intro h; cases h)
  exact MachineTileSquares.Normalized.square_accepts symbols hall hf hk

end Normalized
end PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles
