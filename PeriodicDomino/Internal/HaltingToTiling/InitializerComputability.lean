module

/-
Effective finite descriptions of initialized machines. Prefix programs and
finite support lists are primitive recursive. A uniform primitive-recursive
transition function makes their finite tables effective without having to
compute a source-dependent subtype encoding.
-/
public import PeriodicDomino.Internal.HaltingToTiling.BlankInitializer

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.BlankInitializer

open Turing

variable {Γ Q : Type}

/-- An explicit coding of move-left, move-right, and write-symbol instructions. -/
def instructionEquiv : TM0.Stmt Γ ≃ Bool ⊕ Γ where
  toFun
    | .move .left => .inl false
    | .move .right => .inl true
    | .write a => .inr a
  invFun
    | .inl false => .move .left
    | .inl true => .move .right
    | .inr a => .write a
  left_inv s := by cases s with
    | move d => cases d <;> rfl
    | write _ => rfl
  right_inv s := by cases s with
    | inl b => cases b <;> rfl
    | inr _ => rfl

instance [Primcodable Γ] : Primcodable (TM0.Stmt Γ) :=
  Primcodable.ofEquiv _ instructionEquiv

variable [Primcodable Γ] [Primcodable Q]

theorem primrec_write : Primrec (TM0.Stmt.write : Γ → TM0.Stmt Γ) :=
  (Primrec.of_equiv_symm (e := instructionEquiv)).comp Primrec.sumInr

theorem primrec_program : Primrec (program : List Γ → List (TM0.Stmt Γ)) := by
  open Primrec in
  exact (list_rec Primrec.id (const [])
    (list_cons.comp (primrec_write.comp (fst.comp snd))
      (list_cons.comp (const (.move .right))
        (list_append.comp (snd.comp (snd.comp snd)) (const [.move .left])))).to₂).of_eq
    (fun l => by induction l <;> simp_all [program])

private theorem primrec_tails {α : Type} [Primcodable α] :
    Primrec (List.tails : List α → List (List α)) := by
  open Primrec in
  exact (list_rec Primrec.id (const [[]])
    (list_cons.comp
      (list_cons.comp (fst.comp snd) (fst.comp (snd.comp snd)))
      (snd.comp (snd.comp snd))).to₂).of_eq
    (fun l => by induction l <;> simp_all)

noncomputable section

variable [Fintype Q]

/-- A fixed enumeration is a constant, not a per-source choice of machine. -/
def labels : List Q := Finset.univ.toList

def supportList (code : List (TM0.Stmt Γ)) : List (State Γ Q) :=
  code.tails.map Sum.inl ++ (labels (Q := Q)).map Sum.inr

theorem primrec_supportList : Primrec (supportList (Γ := Γ) (Q := Q)) := by
  open Primrec in
  exact list_append.comp
    (list_map primrec_tails (sumInl.comp snd).to₂) (const _)

omit [Primcodable Γ] [Primcodable Q] in
@[simp] theorem mem_supportList (code : List (TM0.Stmt Γ)) (q : State Γ Q) :
    q ∈ supportList code ↔ q ∈ support code := by
  classical
  simp [supportList, support, labels]

variable [Inhabited Γ] [Inhabited Q] [Fintype Γ]

omit [Inhabited Γ] in
/-- The transition algorithm is uniform even on prefix labels. It does not
inspect a classically selected source-dependent finite-control encoding. -/
theorem primrec_machine (M : TM0.Machine Γ Q) : Primrec₂ (machine M) := by
  open Primrec in
  have hp : Primrec₂ (fun code a => machine M (Sum.inl code) a) :=
    (list_casesOn fst
      (option_some.comp ((const (Sum.inr (default : Q))).pair (primrec_write.comp snd)))
      (option_some.comp ((sumInl.comp (snd.comp snd)).pair (fst.comp snd))).to₂).to₂.of_eq
        (fun code a => by cases code <;> rfl)
  have hr : Primrec₂ (fun q a => machine M (Sum.inr q) a) :=
    (option_map (Primrec.dom_finite (fun p : Q × Γ => M p.1 p.2))
      ((sumInr.comp (fst.comp snd)).pair (snd.comp snd)).to₂).to₂
  exact (sumCasesOn fst
    (hp.comp snd (snd.comp fst)).to₂
    (hr.comp snd (snd.comp fst)).to₂).to₂.of_eq (fun q a => by cases q <;> rfl)

/-- Every supported label and every scanned symbol have an entry. -/
def transitionTable (M : TM0.Machine Γ Q) (code : List (TM0.Stmt Γ)) :
    List (State Γ Q × Γ × Option (State Γ Q × TM0.Stmt Γ)) :=
  (supportList code).flatMap fun q =>
    (Finset.univ.toList : List Γ).map fun a => (q, a, machine M q a)

omit [Inhabited Γ] in
theorem primrec_transitionTable (M : TM0.Machine Γ Q) : Primrec (transitionTable M) := by
  open Primrec in
  exact list_flatMap primrec_supportList
    (list_map (const (Finset.univ.toList : List Γ))
      ((snd.comp fst).pair (snd.pair
        ((primrec_machine M).comp (snd.comp fst) snd))).to₂).to₂

omit [Primcodable Γ] [Primcodable Q] [Inhabited Γ] in
/-- This table describes precisely the closed finite support, with no missing
symbol cases and no invented transitions. -/
theorem mem_transitionTable (M : TM0.Machine Γ Q) (code : List (TM0.Stmt Γ))
    (q : State Γ Q) (a : Γ) (next : Option (State Γ Q × TM0.Stmt Γ)) :
    (q, a, next) ∈ transitionTable M code ↔
      q ∈ support code ∧ machine M q a = next := by
  classical
  simp only [transitionTable, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and, Prod.mk.injEq, mem_supportList]
  aesop

end

namespace Universal

open UniversalMachine

/-- Halting on blank tape for a finite prefix program attached to the fixed
universal machine. `runBlank` uses the genuinely finite restricted controller. -/
def HaltsBlank (code : List (TM0.Stmt Alphabet)) : Prop :=
  (runBlank code UniversalMachine.finiteMachine).Dom

def codeToPrefix (c : Nat.Partrec.Code) : List (TM0.Stmt Alphabet) := program (input c)

theorem primrec_codeToPrefix : Primrec codeToPrefix := primrec_program.comp primrec_input

theorem codeToPrefix_correct (c : Nat.Partrec.Code) :
    (c.eval 0).Dom ↔ HaltsBlank (codeToPrefix c) := by
  exact (finite_halting_iff c).symm.trans
    (finite_blank_halting_iff UniversalMachine.finiteMachine (input c)).symm

theorem halting_manyOneReducible_blank :
    (fun c : Nat.Partrec.Code => (c.eval 0).Dom) ≤₀ HaltsBlank :=
  ⟨codeToPrefix, primrec_codeToPrefix.to_comp, codeToPrefix_correct⟩

theorem haltsBlank_not_computable : ¬ ComputablePred HaltsBlank := by
  intro h
  exact ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible halting_manyOneReducible_blank h)

/-- A primitive-recursive finite transition-table description for each code. -/
theorem primrec_sourceTable :
    Primrec (fun c => transitionTable UniversalMachine.finiteMachine (codeToPrefix c)) :=
  (primrec_transitionTable _).comp primrec_codeToPrefix

end Universal
end PeriodicDomino.Internal.HaltingToTiling.BlankInitializer
