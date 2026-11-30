module

/-
A fixed finite-control machine for halting on input zero.

Mathlib chooses one list-language program implementing the universal evaluator.
That choice is made once, not separately for each source program. Its TM2/TM1/TM0
translations and finite control support are therefore fixed as well. Only the
finite input changes. The final machine is restricted to its finite control
support. This module proves semantics and genuine finite control.
`MachineComputability.lean` proves the input coding primitive recursive and
packages the machine-language reduction. Neither module constructs Wang tiles.
-/
public import Mathlib.Computability.Halting
public import Mathlib.Computability.TuringMachine.ToPartrec

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PeriodicDomino.Internal.HaltingToTiling.UniversalMachine

open Turing

/-- Evaluate the program numbered `n` on input zero. -/
def evalAtZero (n : ℕ) : Part ℕ :=
  (Denumerable.ofNat Nat.Partrec.Code n).eval 0

theorem evalAtZero_partrec : Partrec evalAtZero :=
  Nat.Partrec.Code.eval_part.comp (Computable.ofNat _) (Computable.const 0)

/-- A single fixed list-language program, not a per-source noncomputable compiler. -/
def program : ToPartrec.Code :=
  Classical.choose (ToPartrec.Code.exists_code
    (Nat.Partrec'.part_iff₁.mpr evalAtZero_partrec))

theorem program_eval (n : ℕ) : program.eval [n] = (fun a => [a]) <$> evalAtZero n := by
  have h := Classical.choose_spec (ToPartrec.Code.exists_code
    (Nat.Partrec'.part_iff₁.mpr evalAtZero_partrec))
      (List.Vector.cons n List.Vector.nil)
  exact h

/-- The Mathlib evaluator has exactly four stacks. -/
local instance : Fintype PartrecToTM2.K' where
  elems := {.main, .rev, .aux, .stack}
  complete k := by cases k <;> simp

/-- Install the chosen program's start label when applying Mathlib's compilers.
Public runs below store this start explicitly, avoiding reliance on a caller's
`Inhabited` instances. -/
local instance : Inhabited PartrecToTM2.Λ' :=
  ⟨PartrecToTM2.trNormal program PartrecToTM2.Cont'.halt⟩

def tm2 := PartrecToTM2.tr

def tm2Support : Finset PartrecToTM2.Λ' :=
  PartrecToTM2.codeSupp program PartrecToTM2.Cont'.halt

theorem tm2_supports : TM2.Supports tm2 tm2Support :=
  PartrecToTM2.tr_supports program PartrecToTM2.Cont'.halt

def tm1 := TM2to1.tr tm2

def tm1Support := TM2to1.trSupp tm2 tm2Support

theorem tm1_supports : TM1.Supports tm1 tm1Support :=
  TM2to1.tr_supports (M := tm2) tm2_supports

abbrev Alphabet := TM2to1.Γ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ')
abbrev State := TM1to0.Λ' tm1

/-- One deterministic single-tape move-or-write machine, fixed for all source codes. -/
def machine : TM0.Machine Alphabet State := TM1to0.tr tm1

def support : Finset State := TM1to0.trStmts tm1 tm1Support

def start : State := default

/-- Every scanned symbol keeps all supported states within the same finite set. -/
theorem machine_supports : @TM0.Supports Alphabet State ⟨start⟩ machine (support : Set State) :=
  TM1to0.tr_supports (M := tm1) tm1_supports

theorem alphabet_finite : Finite Alphabet := by
  unfold Alphabet TM2to1.Γ'
  infer_instance

/-- The source program is data on the fixed machine's input tape. -/
def input (c : Nat.Partrec.Code) : List Alphabet :=
  TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [Encodable.encode c])

def initial (c : Nat.Partrec.Code) : TM0.Cfg Alphabet State :=
  ⟨start, Tape.mk₁ (input c)⟩

def run (c : Nat.Partrec.Code) : Part (TM0.Cfg Alphabet State) :=
  StateTransition.eval (TM0.step machine) (initial c)

private theorem tm2_initial (n : ℕ) :
    TM2.init (Λ := PartrecToTM2.Λ') (σ := Option PartrecToTM2.Γ')
      PartrecToTM2.K'.main (PartrecToTM2.trList [n]) =
    PartrecToTM2.init program [n] := by
  unfold TM2.init PartrecToTM2.init
  congr 1
  funext k
  cases k <;> simp [PartrecToTM2.K'.elim, Function.update]

/-- Exact agreement with the fixed-input halting predicate already used by Main.
This is a semantic machine adapter, not yet a computable reduction to tiles. -/
theorem halting_iff (c : Nat.Partrec.Code) :
    (run c).Dom ↔ (c.eval 0).Dom := by
  have h0 := TM1to0.tr_eval (M := tm1) (input c)
  have h1 := TM2to1.tr_eval_dom (M := tm2) PartrecToTM2.K'.main
    (PartrecToTM2.trList [Encodable.encode c])
  have h2 := PartrecToTM2.tr_eval program [Encodable.encode c]
  change (TM0.eval (TM1to0.tr tm1) (input c)).Dom ↔ (c.eval 0).Dom
  rw [h0]
  change (TM1.eval (TM2to1.tr tm2)
    (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [Encodable.encode c]))).Dom ↔ _
  rw [h1]
  unfold TM2.eval
  rw [tm2_initial]
  change (StateTransition.eval (TM2.step PartrecToTM2.tr)
    (PartrecToTM2.init program [Encodable.encode c])).Dom ↔ _
  rw [h2, program_eval]
  simp [evalAtZero]

/-- Restrict the fixed machine to its closed finite control support. -/
abbrev Control := ↥support

instance : Fintype Control := inferInstanceAs (Fintype ↥support)

def controlStart : Control := ⟨start, machine_supports.1⟩

instance : Inhabited Control := ⟨controlStart⟩

/-- Outside-support states are irrelevant; choose the initial state as a total
fallback solely to use Mathlib's machine relabeling interface. -/
def restrictState (q : State) : Control := by
  classical
  exact if h : q ∈ support then ⟨q, h⟩ else controlStart

theorem restrictState_val (q : State) (hq : q ∈ support) :
    (restrictState q).val = q := by
  simp [restrictState, hq]

def stateMap : PointedMap State Control where
  f := restrictState
  map_pt' := by
    change restrictState start = controlStart
    apply Subtype.ext
    exact restrictState_val _ machine_supports.1

def alphabetId : PointedMap Alphabet Alphabet := ⟨id, rfl⟩

/-- The final control type is genuinely finite, not merely finitely supported. -/
def finiteMachine : TM0.Machine Alphabet Control :=
  machine.map alphabetId alphabetId stateMap Subtype.val

def finiteRun (c : Nat.Partrec.Code) : Part (TM0.Cfg Alphabet Control) :=
  StateTransition.eval (TM0.step finiteMachine) ⟨controlStart, Tape.mk₁ (input c)⟩

theorem finite_halting_iff (c : Nat.Partrec.Code) :
    (finiteRun c).Dom ↔ (c.eval 0).Dom := by
  have hsim := TM0.Machine.map_respects machine alphabetId
    alphabetId stateMap Subtype.val machine_supports
    (fun _ => rfl) restrictState_val
  have hinit : (initial c).q ∈ (support : Set State) ∧
      TM0.Cfg.map alphabetId stateMap (initial c) =
        ⟨controlStart, Tape.mk₁ (input c)⟩ := by
    refine ⟨machine_supports.1, ?_⟩
    change TM0.Cfg.map alphabetId stateMap (TM0.init (input c)) = _
    rw [TM0.map_init]
    simp [TM0.init, alphabetId]
    rfl
  exact (StateTransition.tr_eval_dom hsim hinit).trans (halting_iff c)

end PeriodicDomino.Internal.HaltingToTiling.UniversalMachine
