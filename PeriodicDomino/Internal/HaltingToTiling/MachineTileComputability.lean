module

/-
Primitive-recursive enumeration of the actual finite machine palette. Combined
with the square proofs this gives undecidability of initialized finite-square
existence, not periodic tilability. MachineBoardSource supplies the combined
alphabet separately; MachineBoardCorrectness and MachineBoardComputability
prove its full periodic correctness and exact-family computability.
-/
public import PeriodicDomino.Internal.HaltingToTiling.MachineTileSquarePadding

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 256

namespace PeriodicDomino.Internal.HaltingToTiling.MachineTileAlphabet

open MachineTiles Primrec

variable {Γ Q : Type} [Primcodable Γ] [Primcodable Q]

theorem primrec_copy : Primrec (copy : Γ → Tile Γ Q) :=
  (Primrec.id.pair (const none)).pair ((const none).pair ((const none).pair
    ((Primrec.id.pair (const none)).pair ((const none).pair (const none)))))

theorem primrec_mergeNorth : Primrec₂ (mergeNorth : Γ → Q → Tile Γ Q) :=
  ((fst.pair (const none)).pair ((option_some.comp snd).pair ((const none).pair
    ((fst.pair (option_some.comp snd)).pair ((const none).pair (const none)))))).to₂

theorem primrec_mergeWest : Primrec₂ (mergeWest : Γ → Q → Tile Γ Q) :=
  ((fst.pair (const none)).pair ((const none).pair ((option_some.comp snd).pair
    ((fst.pair (option_some.comp snd)).pair ((const none).pair (const none)))))).to₂

theorem primrec_transition : Primrec (transition : Command Γ Q → Tile Γ Q) := by
  have ha : Primrec (fun v : Command Γ Q => v.2.1) := fst.comp snd
  have hq : Primrec (fun v : Command Γ Q => v.1) := fst
  have hq' : Primrec (fun v : Command Γ Q => v.2.2.1) := fst.comp (snd.comp snd)
  have hb : Primrec (fun v : Command Γ Q => v.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hd : Primrec (fun v : Command Γ Q => v.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have hs := option_some.comp hq'
  exact ((ha.pair (option_some.comp hq)).pair ((const none).pair ((const none).pair
    ((hb.pair (ite (Primrec.eq.comp hd (const none)) hs (const none))).pair
      ((ite (Primrec.eq.comp hd (const (some true))) hs (const none)).pair
        (ite (Primrec.eq.comp hd (const (some false))) hs (const none))))))).of_eq (by
    rintro ⟨q, a, q', b, dir⟩
    cases dir with
    | none => rfl
    | some dir => cases dir <;> rfl)

/-- Uniform in both finite control tags and stored rows, for any fixed finite
symbol list. The alphabet need not have an executable `Fintype` enumeration. -/
theorem primrec_tiles (symbols : List Γ) :
    Primrec (fun p : List Q × List (Command Γ Q) => tiles symbols p.1 p.2) := by
  exact list_append.comp
    (list_append.comp (const (symbols.map copy))
      (list_flatMap (const symbols)
        (list_flatMap (fst.comp fst)
          (list_cons.comp (primrec_mergeNorth.comp (snd.comp fst) snd)
            (list_cons.comp (primrec_mergeWest.comp (snd.comp fst) snd) (const []))).to₂).to₂))
    (list_map snd (primrec_transition.comp snd).to₂)

end PeriodicDomino.Internal.HaltingToTiling.MachineTileAlphabet

namespace PeriodicDomino.Internal.HaltingToTiling.MachineTileFinitePatches

open MachineTiles Primrec

variable {Γ Q : Type} [Primcodable Γ] [Primcodable Q]

theorem primrec_targets : Primrec (targets : List (Command Γ Q) → List Q) :=
  list_map Primrec.id ((fst.comp (snd.comp snd)).comp snd).to₂

theorem primrec_palette (symbols : List Γ) : Primrec (palette (Q := Q) symbols) :=
  (MachineTileAlphabet.primrec_tiles symbols).comp (primrec_targets.pair Primrec.id)

end PeriodicDomino.Internal.HaltingToTiling.MachineTileFinitePatches

namespace PeriodicDomino.Internal.HaltingToTiling.MachineTileSquares.Normalized.Universal

open MachineTiles MachineTileFinitePatches UniversalMachine QuiescentNormalization

noncomputable def codeToPalette (c : Nat.Partrec.Code) :
    List (Tile (TapeCleanup.Cell Alphabet) (State (BlankInitializer.State Alphabet Control))) :=
  palette MachineTileFinitePatches.Normalized.Universal.symbols (NormalizedTables.Universal.codeToTable c)

theorem primrec_codeToPalette : Primrec codeToPalette :=
  (primrec_palette _).comp NormalizedTables.Universal.primrec_codeToTable

/-- Existence of an initialized accepting square of the scaffold-compatible
size, over an arbitrary finite palette. The palette need not carry a run. -/
def HasSquare (ts : List (Tile (TapeCleanup.Cell Alphabet)
    (State (BlankInitializer.State Alphabet Control)))) : Prop :=
  ∃ n, Square ts .init (.clean .done) (boardSize n)

theorem halting_manyOneReducible_squares :
    (fun c : Nat.Partrec.Code => (c.eval 0).Dom) ≤₀ HasSquare :=
  ⟨codeToPalette, primrec_codeToPalette.to_comp, boardSize_code_correct⟩

theorem hasSquare_not_computable : ¬ ComputablePred HasSquare := by
  intro h
  exact ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible halting_manyOneReducible_squares h)

end PeriodicDomino.Internal.HaltingToTiling.MachineTileSquares.Normalized.Universal
