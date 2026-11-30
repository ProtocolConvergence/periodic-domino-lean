module

/- Expand finite Wang grids into the exact nine-cell action encoding. -/
public import PeriodicDomino.Internal.Encoding
public import PeriodicDomino.Periodicity
import PeriodicDomino.Symmetry

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Wang
open PeriodicDomino.Internal

/-- A finite commuting grid whose labels are actual members of the source set. -/
abbrev WangGrid (ts : NwDeterministicTileSet) :=
  FiniteGrid {t : Tile // t ∈ ts.tiles}
    (fun a b => a.val.E = b.val.W) (fun a b => a.val.S = b.val.N)

private theorem periodic_of_row_shift {s : Finset Tile} {f : ℤ → ℤ → Tile}
    (hf : IsTiling s f) {dr dc : ℤ} (hr : dr ≠ 0)
    (hp : ∀ r c, f (r+dr) (c+dc) = f r c) : HasPeriodicTiling s := by
  rcases lt_or_gt_of_ne hr with h | h
  · apply hasPeriodicTiling_of_matching_row_rays hf dr 0 dc 0 h
    intro n _
    simpa [add_comm] using congrArg Tile.S (hp 0 n)
  · apply hasPeriodicTiling_of_matching_row_rays hf 0 dr 0 dc h
    intro n _
    simpa [add_comm] using congrArg Tile.S (hp 0 n).symm

/-- The one-vector PDP definition already suffices for a finite grid. -/
theorem PDP.finiteGrid {ts : NwDeterministicTileSet} (h : PDP ts) : Nonempty (WangGrid ts) := by
  obtain ⟨f,hH,hV,hmem,dx,dy,hne,hp⟩ := h
  have hf : IsTiling ts.tiles (fun r c => f c r) :=
    ⟨fun r c => hV c r, fun r c => hH c r, fun r c => hmem c r⟩
  have rect : HasPeriodicTiling ts.tiles := by
    rcases hne with hx | hy
    · apply (hasPeriodicTiling_transpose_iff _).mp
      exact periodic_of_row_shift hf.transpose hx (dc := dy)
        (fun r c => congrArg Tile.transpose (hp r c))
    · exact periodic_of_row_shift hf hy (dc := dx) (fun r c => hp c r)
  obtain ⟨p, h, w, ⟨south, east, mem⟩, hh, hw, pr, pc⟩ := rect
  -- Use the actual fundamental rectangle as the encoder's coarse grid.
  refine ⟨{ Node := Fin w × Fin h
            finite := inferInstance
            nonempty := ⟨⟨⟨0,hw⟩, ⟨0,hh⟩⟩⟩
            west := fun (x,y) => (torusPred x,y)
            north := fun (x,y) => (x,torusPred y)
            commute := fun _ => rfl
            label := fun (x,y) => ⟨p y.val x.val, mem _ _⟩
            horizontal := ?_
            vertical := ?_ }⟩
  · rintro ⟨x,y⟩
    simpa only [torusPred, torusIndex_cast, periodic_int_mod _ _ (pc y.val),
      sub_add_cancel] using! east y.val ((x.val:ℤ)-1)
  · rintro ⟨x,y⟩
    have wrap := periodic_int_mod (fun r => p r x.val) h (fun r => pr r x.val) ((y.val:ℤ)-1)
    change (p (torusPred y).val x.val).S = (p y.val x.val).N
    simpa only [torusPred, torusIndex_cast, wrap, sub_add_cancel] using! south ((y.val:ℤ)-1) x.val

/-- The standard (untransposed) action at each position in a macro tile. -/
def standardBlock (t : Tile) (r c : Fin 3) : BlockTile where
  row := r
  col := c
  colorW := match r.val,c.val with
    | 0,0 => .edgeH t.W
    | 0,1 => .southEast t.S t.E
    | 0,_ => .eastHH t.E
    | 1,0 => .vertical
    | 1,1 => .southVV t.S
    | 1,_ => .cross
    | _,0 => .dollar
    | _,1 => .edgeV t.S
    | _,_ => .horizontal
  colorN := match r.val,c.val with
    | 0,0 => .edgeV t.N
    | 0,1 => .horizontal
    | 0,_ => .dollar
    | 1,0 => .southEast t.S t.E
    | 1,1 => .eastHH t.E
    | 1,_ => .edgeH t.E
    | _,0 => .southVV t.S
    | _,1 => .cross
    | _,_ => .vertical
  colorSE := match r.val,c.val with
    | 0,0 => .southEast t.S t.E
    | 0,1 => .eastHH t.E
    | 0,_ => .edgeH t.E
    | 1,0 => .southVV t.S
    | 1,1 => .cross
    | 1,_ => .vertical
    | _,0 => .edgeV t.S
    | _,1 => .horizontal
    | _,_ => .dollar
  mirrored := false

theorem standardBlock_mem (t : Tile) (r c : Fin 3) : standardBlock t r c ∈ blockTiles t := by
  fin_cases r <;> fin_cases c <;> simp [standardBlock,blockTiles]

namespace WangGrid

variable {ts : NwDeterministicTileSet} (g : WangGrid ts)

/-- Expand each coarse node to a 3×3 block; only block-boundary predecessors
change the coarse node. Coordinates are (source node, row, column). -/
abbrev MicroNode := g.Node × Fin 3 × Fin 3

def microWest (a : g.MicroNode) : g.MicroNode :=
  (if a.2.2.val = 0 then g.west a.1 else a.1, a.2.1, torusPred a.2.2)

def microNorth (a : g.MicroNode) : g.MicroNode :=
  (if a.2.1.val = 0 then g.north a.1 else a.1, torusPred a.2.1, a.2.2)

def microColor (a : g.MicroNode) : Genome :=
  (standardBlock (g.label a.1).val a.2.1 a.2.2).colorSE.toGenome

theorem micro_commute : Function.Commute g.microWest g.microNorth := by
  rintro ⟨n,r,c⟩
  fin_cases r <;> fin_cases c <;> simp [microWest,microNorth,g.commute n]

/-- All nine local actions, including the payload-bearing seed at the two
coarse seams, are members of the original finite encoding. -/
theorem micro_action (a : g.MicroNode) :
    (g.microColor (g.microWest a),g.microColor (g.microNorth a),g.microColor a) ∈
      (tileSetToCirclife ts).xi := by
  rcases a with ⟨n,r,c⟩
  apply Finset.mem_image.mpr
  refine ⟨standardBlock (g.label n).val r c,
    Finset.mem_biUnion.mpr ⟨(g.label n).val,(g.label n).property,standardBlock_mem _ r c⟩,?_⟩
  have hW := g.horizontal n
  have hN := g.vertical n
  fin_cases r <;> fin_cases c <;>
    simp [microColor,microWest,microNorth,standardBlock,torusPred,torusIndex,hW,hN]

/-- Macro expansion followed by finite commuting-map extraction. -/
theorem actionTorus (g : WangGrid ts) : Nonempty (ActionTorus (tileSetToCirclife ts).xi) :=
  actionTorus_of_finite_commuting_parents _ g.microColor g.microWest g.microNorth
    g.micro_commute g.micro_action

end WangGrid

/-- Source Wang tilings with one arbitrary nonzero period yield finite action
tori, without assuming a rectangular or second source period. -/
theorem pdp_to_actionTorus (ts : NwDeterministicTileSet) (h : PDP ts) :
    Nonempty (ActionTorus (tileSetToCirclife ts).xi) := by
  obtain ⟨g⟩ := h.finiteGrid
  exact g.actionTorus

end PeriodicDomino.Wang
