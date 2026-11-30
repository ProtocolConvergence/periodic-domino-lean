module

/-
Restrict raw staircase patches to the explicit finite machine palette. All
edge-state signals are targets of stored rows, even though the structural
control type may be infinite. Thus the machine patch equivalence really uses
finite lists of tiles, without an input-dependent finite-subtype recoding.
-/
public import PeriodicDomino.Internal.HaltingToTiling.MachineTileRuns
public import PeriodicDomino.Internal.HaltingToTiling.MachineTileAlphabet

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.MachineTileFinitePatches

open MachineTiles MachineTileRows

variable {Γ Q : Type}

abbrev Tile := MachineTileAlphabet.Tile

def targets (rows : List (Command Γ Q)) : List Q := rows.map fun v => v.2.2.1

def palette (symbols : List Γ) (rows : List (Command Γ Q)) : List (Tile Γ Q) :=
  MachineTileAlphabet.tiles symbols (targets rows) rows

def SignalSupported (rows : List (Command Γ Q)) (s : Option Q) : Prop :=
  ∀ q, s = some q → q ∈ targets rows

theorem none_supported (rows : List (Command Γ Q)) : SignalSupported rows none := by
  intro q h; cases h

theorem east_supported {rows : List (Command Γ Q)}
    {c d : Corner Γ Q} {n w e s : Option Q} (h : Rule rows c n w d e s) :
    SignalSupported rows e := by
  cases h <;> intro q hq <;> cases hq
  rename_i hm
  exact List.mem_map.mpr ⟨_, hm, rfl⟩

theorem south_supported {rows : List (Command Γ Q)}
    {c d : Corner Γ Q} {n w e s : Option Q} (h : Rule rows c n w d e s) :
    SignalSupported rows s := by
  cases h <;> intro q hq <;> cases hq
  rename_i hm
  exact List.mem_map.mpr ⟨_, hm, rfl⟩

private theorem copy_mem (symbols : List Γ) (rows : List (Command Γ Q))
    {a : Γ} (ha : a ∈ symbols) : MachineTileAlphabet.copy a ∈ palette symbols rows := by
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨a, ha, rfl⟩

private theorem merging_mem (symbols : List Γ) (rows : List (Command Γ Q))
    {a : Γ} {q : Q} (ha : a ∈ symbols) (hq : q ∈ targets rows) :
    MachineTileAlphabet.mergeNorth a q ∈ palette symbols rows ∧
      MachineTileAlphabet.mergeWest a q ∈ palette symbols rows := by
  have hm : ∀ t ∈ [MachineTileAlphabet.mergeNorth a q, MachineTileAlphabet.mergeWest a q],
      t ∈ palette symbols rows := by
    intro t ht
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨q, hq, ht⟩⟩
  exact ⟨hm _ (by simp), hm _ (by simp)⟩

private theorem transition_mem (symbols : List Γ) {rows : List (Command Γ Q)}
    {v : Command Γ Q} (hv : v ∈ rows) : MachineTileAlphabet.transition v ∈ palette symbols rows := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨v, hv, rfl⟩

theorem rule_mem_palette (symbols : List Γ) {rows : List (Command Γ Q)}
    {c d : Corner Γ Q} {n w e s : Option Q} (h : Rule rows c n w d e s)
    (hc : c.1 ∈ symbols) (hn : SignalSupported rows n) (hw : SignalSupported rows w) :
    (c, n, w, d, e, s) ∈ palette symbols rows := by
  cases h with
  | copy => exact copy_mem symbols rows hc
  | mergeNorth a q => exact (merging_mem symbols rows hc (hn q rfl)).1
  | mergeWest a q => exact (merging_mem symbols rows hc (hw q rfl)).2
  | right hm => exact transition_mem symbols hm
  | left hm => exact transition_mem symbols hm
  | stay hm => exact transition_mem symbols hm

/-- Unlike `Strip`, every step here chooses an actual member of a finite list. -/
inductive PaletteStrip (ts : List (Tile Γ Q)) :
    List (Corner Γ Q) → List (Option Q) → Option Q →
    List (Corner Γ Q) → List (Option Q) → Option Q → Prop
  | nil (w : Option Q) : PaletteStrip ts [] [] w [] [] w
  | cons {c d : Corner Γ Q} {n w e s z : Option Q}
      {cs ds : List (Corner Γ Q)} {ns ss : List (Option Q)}
      (tile : (c, n, w, d, e, s) ∈ ts) (rest : PaletteStrip ts cs ns e ds ss z) :
      PaletteStrip ts (c :: cs) (n :: ns) w (d :: ds) (s :: ss) z

theorem paletteStrip_forget (symbols : List Γ) (rows : List (Command Γ Q))
    {cs ds : List (Corner Γ Q)} {ns ss : List (Option Q)} {w z : Option Q}
    (h : PaletteStrip (palette symbols rows) cs ns w ds ss z) : Strip rows cs ns w ds ss z := by
  induction h with
  | nil => exact .nil _
  | cons ht _ ih => exact .cons (MachineTileAlphabet.mem_tiles_valid _ _ _ ht) ih

theorem strip_finite (symbols : List Γ) (hall : ∀ a, a ∈ symbols)
    {rows : List (Command Γ Q)} {cs ds : List (Corner Γ Q)} {ns ss : List (Option Q)} {w z : Option Q}
    (h : Strip rows cs ns w ds ss z) :
    (∀ s ∈ ns, SignalSupported rows s) → SignalSupported rows w →
      PaletteStrip (palette symbols rows) cs ns w ds ss z ∧
        (∀ s ∈ ss, SignalSupported rows s) := by
  induction h with
  | nil =>
    intro _ _
    exact ⟨.nil _, by simp⟩
  | cons ht _ ih =>
    intro hn hw
    obtain ⟨hp, hss⟩ := ih (fun s hs => hn s (List.mem_cons_of_mem _ hs)) (east_supported ht)
    refine ⟨.cons (rule_mem_palette symbols ht (hall _) (hn _ (by simp)) hw) hp, ?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact south_supported ht
    · exact hss s hs

variable [Inhabited Γ]

/-- Raw geometric row matching using only finite palette membership. -/
def RowStepUsing (ts : List (Tile Γ Q)) (f g : Frontier Γ Q) : Prop :=
  ∃ out south, PaletteStrip ts f.corners f.north none out south none ∧
    g.corners = (default, none) :: out ∧ g.north = south ++ [none] ∧ g.row = f.row + 1

theorem rowStep_forget (symbols : List Γ) (rows : List (Command Γ Q))
    {f g : Frontier Γ Q} (h : RowStepUsing (palette symbols rows) f g) : RowStep rows f g := by
  obtain ⟨out, ss, hp, hc, hn, hy⟩ := h
  exact ⟨out, ss, paletteStrip_forget symbols rows hp, hc, hn, hy⟩

theorem rowStep_finite (symbols : List Γ) (hall : ∀ a, a ∈ symbols)
    {rows : List (Command Γ Q)} {f g : Frontier Γ Q} (h : RowStep rows f g)
    (hnorth : ∀ s ∈ f.north, SignalSupported rows s) :
    RowStepUsing (palette symbols rows) f g ∧ (∀ s ∈ g.north, SignalSupported rows s) := by
  obtain ⟨out, ss, hp, hc, hn, hy⟩ := h
  obtain ⟨hs, hss⟩ := strip_finite symbols hall hp hnorth (none_supported rows)
  refine ⟨⟨out, ss, hs, hc, hn, hy⟩, ?_⟩
  intro s hmem
  rw [hn] at hmem
  rcases List.mem_append.mp hmem with hmem | hmem
  · exact hss s hmem
  · have : s = none := List.mem_singleton.mp hmem
    subst s
    exact none_supported rows

omit [Inhabited Γ] in
theorem north_corner_supported (rows : List (Command Γ Q)) (c : Config Γ Q) (hm : c.mode = .corner) :
    ∀ s ∈ north c, SignalSupported rows s := by
  intro s hs q hq
  rw [hq] at hs
  simp [north, hm, quiet] at hs

theorem reaches_finite (symbols : List Γ) (hall : ∀ a, a ∈ symbols)
    {rows : List (Command Γ Q)} {f g : Frontier Γ Q}
    (h : Relation.ReflTransGen (RowStep rows) f g)
    (hn : ∀ s ∈ f.north, SignalSupported rows s) :
    Relation.ReflTransGen (RowStepUsing (palette symbols rows)) f g := by
  have hh : Relation.ReflTransGen (RowStepUsing (palette symbols rows)) f g ∧
      (∀ s ∈ g.north, SignalSupported rows s) := by
    induction h with
    | refl => exact ⟨.refl, hn⟩
    | tail _ hs ih =>
      obtain ⟨hr, hn'⟩ := rowStep_finite symbols hall hs ih.2
      exact ⟨ih.1.tail hr, hn'⟩
  exact hh.1

theorem reaches_forget (symbols : List Γ) (rows : List (Command Γ Q))
    {f g : Frontier Γ Q} (h : Relation.ReflTransGen (RowStepUsing (palette symbols rows)) f g) :
    Relation.ReflTransGen (RowStep rows) f g := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (rowStep_forget symbols rows hs)

namespace Normalized

open TapeCleanup QuiescentNormalization

variable {Γ' Q' : Type}

/-- Acceptance expressed entirely by finite palette strips and geometric
frontiers, with the same blank/origin endpoint as the normalized source. -/
def AcceptingPatch (symbols : List (Cell Γ')) (rows : List (NormalizedTables.Row Γ' Q')) : Prop :=
  ∃ n d, d.mode = .corner ∧ interpret d = final ∧
    Relation.ReflTransGen (RowStepUsing (palette symbols rows))
      (encode (pad n MachineTileRows.Normalized.start)) (encode d)

theorem acceptingPatch_iff (symbols : List (Cell Γ')) (hall : ∀ a, a ∈ symbols)
    {rows : List (NormalizedTables.Row Γ' Q')} (hf : Functional rows) :
    AcceptingPatch symbols rows ↔ NormalizedTables.Accepts rows := by
  rw [← MachineTileRows.Normalized.acceptingPatch_iff hf]
  constructor
  · rintro ⟨n, d, hm, he, hr⟩
    exact ⟨n, d, hm, he, reaches_forget symbols rows hr⟩
  · rintro ⟨n, d, hm, he, hr⟩
    exact ⟨n, d, hm, he, reaches_finite symbols hall hr
      (north_corner_supported rows _ rfl)⟩

namespace Universal

open UniversalMachine

noncomputable def symbols : List (Cell Alphabet) := Finset.univ.toList

theorem mem_symbols (a : Cell Alphabet) : a ∈ symbols := by simp [symbols]

theorem code_correct (c : Nat.Partrec.Code) :
    (c.eval 0).Dom ↔ AcceptingPatch symbols (NormalizedTables.Universal.codeToTable c) :=
  (NormalizedTables.Universal.code_correct c).trans
    (acceptingPatch_iff symbols mem_symbols (MachineTileRows.Normalized.Universal.code_functional c)).symm

end Universal
end Normalized
end PeriodicDomino.Internal.HaltingToTiling.MachineTileFinitePatches
