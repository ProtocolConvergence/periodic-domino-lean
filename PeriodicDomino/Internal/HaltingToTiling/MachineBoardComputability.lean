module

/-
Computability of the unchanged combined code-to-Wang family. A list
presentation is proved extensionally equal to the existing filtered finite
product. Only the final natural-coded block list is converted to a Finset,
using Mathlib's existing denumerable encoding; no replacement instance or
practical enumeration bound is asserted.
-/
public import PeriodicDomino.Internal.HaltingToTiling.MachineBoardEncoding
public import PeriodicDomino.Internal.HaltingToTiling.MachineBoardCorrectness

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles

open scoped BoardBorderTiles MachineBoardTiles
open Primrec FiniteComputability
variable {Γ Q : Type}

noncomputable def scaffoldList : List BoardScaffold.Tile :=
  ((Finset.univ : Finset BoardScaffold.Tile).filter BoardScaffold.Allowed).toList

private theorem mem_scaffoldList (a : BoardScaffold.Tile) : a ∈ scaffoldList ↔ BoardScaffold.Allowed a := by
  simp [scaffoldList]

/-- Enumerate only genuine payloads internally and exactly none on borders. -/
noncomputable def tileList (ts : List (MachineTileAlphabet.Tile Γ Q)) : List (Tile Γ Q) :=
  scaffoldList.flatMap fun ab =>
    if BoardBorderTiles.Internal ab.2 then ts.map (fun m => (ab, some m)) else [(ab, none)]

theorem mem_tileList (ts : List (MachineTileAlphabet.Tile Γ Q)) (t : Tile Γ Q) :
    t ∈ tileList ts ↔ Allowed ts t := by
  simp only [tileList, List.mem_flatMap, mem_scaffoldList]
  constructor
  · rintro ⟨ab, hab, hm⟩
    split_ifs at hm with hi
    · obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
      exact ⟨hab, hi, hm'⟩
    · have ht := List.mem_singleton.mp hm
      subst t
      exact ⟨hab, hi⟩
  · rcases t with ⟨ab, _ | m⟩ <;> intro ht
    · refine ⟨ab, ht.1, ?_⟩
      rw [if_neg ht.2]
      exact List.mem_singleton_self _
    · exact ⟨ab, ht.1, by simp only [ht.2.1, ite_true]; exact List.mem_map.mpr ⟨m, ht.2.2, rfl⟩⟩

def quadList {α : Type} (l : List α) : List (α × α × α × α) :=
  l.product (l.product (l.product l))

theorem mem_quadList {α : Type} (l : List α) (p : α × α × α × α) :
    p ∈ quadList l ↔ p.1 ∈ l ∧ p.2.1 ∈ l ∧ p.2.2.1 ∈ l ∧ p.2.2.2 ∈ l := by
  rcases p with ⟨a,b,c,d⟩
  simp [quadList]

variable [Primcodable Γ] [Primcodable Q]

theorem primrec_tileList : Primrec (tileList (Γ := Γ) (Q := Q)) := by
  have hInternal : PrimrecPred (fun ab : BoardScaffold.Tile => BoardBorderTiles.Internal ab.2) :=
    (dom_finite (fun ab : BoardScaffold.Tile => decide (BoardBorderTiles.Internal ab.2))).primrecPred
  exact list_flatMap (const scaffoldList)
    (ite (hInternal.comp snd)
      (list_map fst (((snd.comp fst).pair (option_some.comp snd)).to₂))
      (list_cons.comp (snd.pair (const none)) (const []))).to₂

private theorem primrec_list_product {α β : Type} [Primcodable α] [Primcodable β] :
    Primrec₂ (List.product : List α → List β → List (α × β)) :=
  (list_flatMap fst (list_map (snd.comp fst) ((snd.comp fst).pair snd).to₂).to₂).to₂

theorem primrec_quadList {α : Type} [Primcodable α] : Primrec (quadList (α := α)) :=
  primrec_list_product.comp Primrec.id
    (primrec_list_product.comp Primrec.id (primrec_list_product.comp Primrec.id Primrec.id))

variable [DecidableEq Γ] [DecidableEq Q]

noncomputable def blockList (ts : List (MachineTileAlphabet.Tile Γ Q))
    (blank : Γ) (initial final : Q) : List NeighborhoodEncoding.Square :=
  ((quadList (tileList ts)).filter fun p =>
    decide (Matches blank initial final p.1 p.2.1 p.2.2.1 p.2.2.2)).map encodeBlock

/-- Exact equality with the original code family, not merely an equisatisfiable
replacement. The original finite-product definitions remain folded. -/
theorem blockList_toFinset (ts : List (MachineTileAlphabet.Tile Γ Q))
    (blank : Γ) (initial final : Q) :
    (blockList ts blank initial final).toFinset = blocks ts blank initial final := by
  ext q
  simp only [blockList, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
    mem_quadList, mem_tileList, blocks, Finset.mem_image]
  constructor
  · rintro ⟨p, ⟨ha, hm⟩, he⟩
    exact ⟨p, (mem_rawBlocks _ _ _ _ _ _ _ _).mpr ⟨ha, hm⟩, he⟩
  · rintro ⟨p, hp, he⟩
    obtain ⟨ha, hm⟩ := (mem_rawBlocks _ _ _ _ _ _ _ _).mp hp
    exact ⟨p, ⟨ha, hm⟩, he⟩

theorem primrec_blockList (blank : Γ) (initial final : Q) :
    Primrec (fun ts => blockList ts blank initial final) :=
  list_map ((listFilter (primrec_matches blank initial final)).comp (primrec_quadList.comp primrec_tileList))
    (primrec_encodeBlock.comp snd).to₂

theorem computable_blocks (blank : Γ) (initial final : Q) :
    Computable (fun ts => blocks ts blank initial final) :=
  (computable_toFinset.comp (primrec_blockList blank initial final).to_comp).of_eq
    (fun ts => blockList_toFinset ts blank initial final)

end PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles

namespace PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles.Normalized.Universal

/-- Computability of the exact proof-carrying family already used by the
semantic theorem. Fixed finite scaffold lookup is independent of the code. -/
theorem computable_codeToTiles : Computable codeToTiles := by
  classical
  unfold codeToTiles compile
  apply NeighborhoodEncoding.computable_compile
  have hb := computable_blocks
    (Γ := TapeCleanup.Cell UniversalMachine.Alphabet)
    (Q := QuiescentNormalization.State (BlankInitializer.State UniversalMachine.Alphabet UniversalMachine.Control))
    default .init (.clean .done)
  exact hb.comp MachineTileSquares.Normalized.Universal.primrec_codeToPalette.to_comp

theorem halting_manyOneReducible_pdp :
    (fun c : Nat.Partrec.Code => (c.eval 0).Dom) ≤₀ PeriodicDomino.Wang.PDP :=
  ⟨codeToTiles, computable_codeToTiles, code_correct⟩

theorem pdp_not_computable : ¬ ComputablePred PeriodicDomino.Wang.PDP := by
  intro h
  exact ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible halting_manyOneReducible_pdp h)

end PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles.Normalized.Universal
