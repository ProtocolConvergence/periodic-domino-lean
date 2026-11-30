module

/-
Trim initialized finite machine patches to fixed-width squares. The eastern
blank boundary is proved from final tape erasure and diagonal transport.
-/
public import PeriodicDomino.Internal.HaltingToTiling.MachineTileSquares

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.MachineTileSquares

open Turing MachineTiles MachineTileRows MachineTileFinitePatches

variable {Γ Q : Type}

theorem paletteStrip_cut {ts : List (Tile Γ Q)}
    {cs ds : List (Corner Γ Q)} {ns ss : List (Option Q)} {w z : Option Q}
    (h : PaletteStrip ts cs ns w ds ss z) (k : ℕ) :
    ∃ mid, PaletteStrip ts (cs.take k) (ns.take k) w (ds.take k) (ss.take k) mid ∧
      PaletteStrip ts (cs.drop k) (ns.drop k) mid (ds.drop k) (ss.drop k) z := by
  induction h generalizing k with
  | nil w =>
    simp only [List.take_nil, List.drop_nil]
    exact ⟨w, .nil _, .nil _⟩
  | cons ht hr ih =>
    cases k with
    | zero => exact ⟨_, .nil _, .cons ht hr⟩
    | succ k =>
      obtain ⟨mid, hp, hs⟩ := ih k
      exact ⟨mid, .cons ht hp, hs⟩

/-- A west signal would immediately produce a headed SE corner. Thus a tail
with no headed output corners and empty final east edge cannot accept one. -/
theorem strip_west_none {rows : List (Command Γ Q)}
    {cs ds : List (Corner Γ Q)} {ns ss : List (Option Q)} {w : Option Q}
    (h : Strip rows cs ns w ds ss none) (ho : ∀ d ∈ ds, d.2 = none) : w = none := by
  cases h with
  | nil => rfl
  | cons ht _ =>
    cases ht <;> try rfl
    have hh := ho _ List.mem_cons_self
    cases hh

variable [Inhabited Γ]

def clip (k : ℕ) (f : Frontier Γ Q) : Frontier Γ Q :=
  ⟨f.row, f.corners.take (k + 1), f.north.take k⟩

theorem clip_row (symbols : List Γ) (rows : List (Command Γ Q)) {f g : Frontier Γ Q}
    (h : RowStepUsing (palette symbols rows) f g) {k : ℕ}
    (hw : k < f.corners.length)
    (he : f.corners.drop k = List.replicate (f.corners.length - k) (default, none))
    (hg : ∀ d ∈ g.corners.drop (k + 1), d.2 = none) :
    Row (palette symbols rows) (clip k f) (clip k g) := by
  obtain ⟨out, ss, hs, hgc, hgn, hgy⟩ := h
  obtain ⟨mid, hp, ht⟩ := paletteStrip_cut hs k
  have hm : mid = none := strip_west_none (paletteStrip_forget symbols rows ht) (by
    simpa only [hgc, List.drop_succ_cons] using hg)
  subst mid
  refine ⟨f.corners.take k, out.take k, ss.take k, ?_, hp, ?_, ?_, hgy⟩
  · change f.corners.take (k + 1) = f.corners.take k ++ [(default, none)]
    rw [List.take_add, he, List.take_replicate]
    rw [Nat.min_eq_left (by omega : 1 ≤ f.corners.length - k)]
    rfl
  · simp only [clip, hgc, List.take_succ_cons]
  · have hl := (paletteStrip_lengths hs).2.2
    change g.north.take k = ss.take k
    rw [hgn, List.take_append]
    simp only [Nat.sub_eq_zero_of_le (show k ≤ ss.length by omega), List.take_zero, List.append_nil]

/-- Every prefix of a run with a blank accepting continuation can be trimmed.
The hypotheses describe its source computation; the result uses only palette
membership and explicit local square-boundary matching. -/
theorem complete_reaches (symbols : List Γ) (hall : ∀ a, a ∈ symbols)
    {rows : List (Command Γ Q)} {c d e : Config Γ Q}
    (h : Relation.ReflTransGen (Advance rows) c d)
    {k : ℕ} (he : Relation.ReflTransGen (Advance rows) d e)
    (hk : rank e ≤ 2 * k) (ht : (interpret e).2.Tape = Tape.mk₁ [])
    (hw : k < (corners c).length) (hn : ∀ s ∈ north c, SignalSupported rows s) :
    Relation.ReflTransGen (Row (palette symbols rows)) (clip k (encode c)) (clip k (encode d)) ∧
      (∀ s ∈ north d, SignalSupported rows s) := by
  induction h with
  | refl => exact ⟨.refl, hn⟩
  | @tail b d hr hs ih =>
    obtain ⟨hp, hb⟩ := ih ((Relation.ReflTransGen.single hs).trans he)
    obtain ⟨hf, hd⟩ := rowStep_finite symbols hall
      (f := encode b) (g := encode d) (advance_fits hs) hb
    have hde := reaches_rank he
    have hbd := advance_rank hs
    have hbc : b.left.length < k := by
      unfold rank at hbd hde hk
      split_ifs at hbd hde hk <;> omega
    have hdc : d.left.length < k + 1 := by
      unfold rank at hde hk
      split_ifs at hde hk <;> omega
    have hbw : k < (corners b).length := by
      obtain ⟨hy, _, hl⟩ := reaches_geometry hr
      omega
    have hbe := eastern_corners_blank ((Relation.ReflTransGen.single hs).trans he) hbc hk ht
    have hdo := eastern_corners_blank he hdc (show rank e ≤ 2 * (k + 1) by omega) ht
    refine ⟨hp.tail (clip_row symbols rows hf hbw hbe ?_), hd⟩
    intro a ha
    change a ∈ (corners d).drop (k + 1) at ha
    rw [hdo] at ha
    exact congrArg Prod.snd (List.mem_replicate.mp ha).2

theorem clip_blank_origin {c : Config Γ Q} (hm : c.mode = .corner)
    (ht : (interpret c).2.Tape = Tape.mk₁ []) (hz : (interpret c).1 = 0) :
    clip c.row (encode c) = bottom c.row c.state := by
  have hx : c.left.length = c.row := by dsimp [interpret] at hz; omega
  obtain ⟨hl, ha, _⟩ := (tape_blank_iff c).mp ht
  have hl' : c.left = List.replicate c.row default := by simpa only [hx] using hl
  apply Frontier.ext
  · rfl
  · simp [clip, encode, bottom, corners, hm, hl', ha, plain, List.take_append,
      List.append_assoc]
  · change (north c).take c.row = List.replicate c.row none
    rw [north_corner_eq c hm, List.take_replicate]
    have hw : c.row ≤ (corners c).length := by simp [corners, plain, hx]
    rw [Nat.min_eq_left hw]

namespace Normalized

open TapeCleanup QuiescentNormalization

variable {Γ' Q' : Type}

theorem clip_start (k n : ℕ) (hk : k ≤ n) :
    clip k (encode (pad n (MachineTileRows.Normalized.start : Config (Cell Γ') (State Q')))) =
      top k .init := by
  apply Frontier.ext
  · rfl
  · simp [clip, encode, pad, MachineTileRows.Normalized.start, corners, plain, top,
      Nat.min_eq_left hk]
  · change (north (pad n MachineTileRows.Normalized.start)).take k = List.replicate k none
    rw [north_corner_eq _ rfl, List.take_replicate]
    have hw : k ≤ (corners (pad n (MachineTileRows.Normalized.start :
        Config (Cell Γ') (State Q')))).length := by
      simp [corners, pad, MachineTileRows.Normalized.start, plain]
      omega
    rw [Nat.min_eq_left hw]

/-- Acceptance supplies an actual square. All side blankness is derived from
head progress and final tape erasure; it is not a hypothesis of the source. -/
theorem accepts_square (symbols : List (Cell Γ')) (hall : ∀ a, a ∈ symbols)
    {rows : List (NormalizedTables.Row Γ' Q')} (hf : Functional rows)
    (h : NormalizedTables.Accepts rows) :
    ∃ k, Square (palette symbols rows) .init (.clean .done) k := by
  obtain ⟨n, d, hm, he, hr⟩ := (MachineTileRows.Normalized.acceptingPatch_iff hf).mpr h
  have hp := (row_reaches_iff hf).mp hr
  have hpos : 0 < d.row := by
    by_contra hh
    have heq := reaches_same_row hp (by
      change d.row = 0
      omega)
    have hstate := congrArg (fun z => z.2.q) he
    rw [heq] at hstate
    cases hstate
  have hfin : interpret (pad d.row d) = final := (interpret_pad _ _).trans he
  have ht := congrArg (fun z => z.2.Tape) hfin
  have hz := congrArg Prod.fst hfin
  have hq := congrArg (fun z => z.2.q) hfin
  have hx : d.left.length = d.row := by
    change (d.left.length : ℤ) - d.row = 0 at hz
    omega
  have hpad := pad_reaches d.row hp
  have hsq := (complete_reaches symbols hall hpad Relation.ReflTransGen.refl
    (k := d.row) (by simp [rank, pad, hm, hx]) ht
    (by simp [corners, pad, MachineTileRows.Normalized.start, plain])
    (north_corner_supported rows _ rfl)).1
  have hend := clip_blank_origin (c := pad d.row d) hm ht hz
  change clip d.row (encode (pad d.row d)) = bottom d.row d.state at hend
  rw [pad_add, clip_start _ _ (by omega), hend] at hsq
  change d.state = .clean .done at hq
  rw [hq] at hsq
  exact ⟨d.row, hpos, hsq⟩

theorem square_iff_accepts (symbols : List (Cell Γ')) (hall : ∀ a, a ∈ symbols)
    {rows : List (NormalizedTables.Row Γ' Q')} (hf : Functional rows) :
    (∃ k, Square (palette symbols rows) .init (.clean .done) k) ↔ NormalizedTables.Accepts rows :=
  ⟨fun ⟨_, h⟩ => square_accepts symbols hall hf h, accepts_square symbols hall hf⟩

namespace Universal

open UniversalMachine

theorem code_correct (c : Nat.Partrec.Code) :
    (c.eval 0).Dom ↔ ∃ k, Square
      (palette MachineTileFinitePatches.Normalized.Universal.symbols
        (NormalizedTables.Universal.codeToTable c)) .init (.clean .done) k :=
  (NormalizedTables.Universal.code_correct c).trans
    (square_iff_accepts _ MachineTileFinitePatches.Normalized.Universal.mem_symbols
      (MachineTileRows.Normalized.Universal.code_functional c)).symm

end Universal
end Normalized
end PeriodicDomino.Internal.HaltingToTiling.MachineTileSquares
