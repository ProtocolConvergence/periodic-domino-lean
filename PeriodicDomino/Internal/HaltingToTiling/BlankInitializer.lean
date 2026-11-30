module

/-
A finite instruction prefix writes a finite input word on a blank tape,
returns the head to its original position, and hands control to a TM0 machine.
This resolves input initialization, not final tape erasure or board geometry.
-/
public import PeriodicDomino.Internal.HaltingToTiling.MachineComputability
public import Mathlib.Data.List.Infix

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.BlankInitializer

open Turing StateTransition

variable {Γ Q : Type} [Inhabited Γ] [Inhabited Q]

/-- Execute one move-or-write instruction. -/
def act (s : TM0.Stmt Γ) (t : Tape Γ) : Tape Γ :=
  match s with
  | .move d => t.move d
  | .write a => t.write a

def execute (code : List (TM0.Stmt Γ)) (t : Tape Γ) : Tape Γ := code.foldl (fun t s => act s t) t

/-- Balanced right/left moves return the head to the starting cell. -/
def program : List Γ → List (TM0.Stmt Γ)
  | [] => []
  | a :: rest => [.write a, .move .right] ++ program rest ++ [.move .left]

omit [Inhabited Γ] in
/-- Exactly one write, one right move, and one left move per input symbol. -/
theorem program_length (word : List Γ) : (program word).length = 3 * word.length := by
  induction word with
  | nil => rfl
  | cons a rest ih => simp [program, ih]; omega

/-- Works with an arbitrary untouched left half-tape, not just the empty one. -/
theorem execute_program (word : List Γ) (left : ListBlank Γ) :
    execute (program word) (Tape.mk' left (ListBlank.mk [])) =
      Tape.mk' left (ListBlank.mk word) := by
  induction word generalizing left with
  | nil => rfl
  | cons a rest ih =>
    simp only [program, execute, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change act (.move .left)
      (execute (program rest) (act (.move .right) (act (.write a)
        (Tape.mk' left (ListBlank.mk []))))) = _
    have hstep : act (.move .right) (act (.write a) (Tape.mk' left (ListBlank.mk []))) =
        Tape.mk' (left.cons a) (ListBlank.mk []) := by
      simp [act, Tape.write_mk', Tape.move_right_mk']
    rw [hstep, ih]
    simp [act, Tape.move_left_mk']

theorem execute_program_blank (word : List Γ) :
    execute (program word) (Tape.mk₁ []) = Tape.mk₁ word :=
  execute_program word (ListBlank.mk [])

/-- Only suffixes of the finite prefix can be visited before normal execution. -/
abbrev State (Γ Q : Type) := List (TM0.Stmt Γ) ⊕ Q

/-- The prefix interpreter is independent of the word. The chosen finite
prefix is the initial control label; normal execution cannot reenter it. -/
def machine (M : TM0.Machine Γ Q) : TM0.Machine Γ (State Γ Q)
  | .inl [], a => some (.inr default, .write a)
  | .inl (s :: rest), _ => some (.inl rest, s)
  | .inr q, a => (M q a).map fun p => (.inr p.1, p.2)

def liftCfg (c : TM0.Cfg Γ Q) : TM0.Cfg Γ (State Γ Q) := ⟨.inr c.q, c.Tape⟩

theorem reaches_execute (M : TM0.Machine Γ Q) (code : List (TM0.Stmt Γ)) (t : Tape Γ) :
    Reaches (TM0.step (machine M)) ⟨.inl code, t⟩ ⟨.inr default, execute code t⟩ := by
  induction code generalizing t with
  | nil =>
    apply Relation.ReflTransGen.single
    simp [TM0.step, machine, execute, Tape.write_self]
  | cons s rest ih =>
    apply Relation.ReflTransGen.head (b := ⟨.inl rest, act s t⟩)
    · cases s <;> rfl
    · exact ih _

theorem machine_respects (M : TM0.Machine Γ Q) :
    Respects (TM0.step M) (TM0.step (machine M))
      (fun a b => liftCfg a = b) := by
  apply fun_respects.mpr
  intro c
  rcases c with ⟨q, t⟩
  cases h : M q t.head with
  | none => simp [FRespects, TM0.step, machine, liftCfg, h]
  | some p =>
    rcases p with ⟨q', s⟩
    simp only [FRespects, TM0.step, h, Option.map_some]
    apply Relation.TransGen.single
    cases s <;> simp [TM0.step, machine, liftCfg, h]

/-- Starting on a blank tape with this prefix halts exactly when the original
machine halts on the supplied word. Initial states and head positions are explicit. -/
theorem blank_halting_iff (M : TM0.Machine Γ Q) (word : List Γ) :
    (eval (TM0.step (machine M)) ⟨.inl (program word), Tape.mk₁ []⟩).Dom ↔
    (eval (TM0.step M) ⟨default, Tape.mk₁ word⟩).Dom := by
  have hr := reaches_execute M (program word) (Tape.mk₁ [])
  rw [execute_program_blank] at hr
  rw [reaches_eval hr]
  exact tr_eval_dom (machine_respects M) rfl

noncomputable section

variable [Fintype Q]

/-- The only added labels are suffixes of the finite instruction list. -/
def support (code : List (TM0.Stmt Γ)) : Finset (State Γ Q) := by
  classical
  exact (code.tails.toFinset.image Sum.inl) ∪ (Finset.univ.image Sum.inr)

omit [Inhabited Γ] [Inhabited Q] in
@[simp] theorem inl_mem_support (code rest : List (TM0.Stmt Γ)) :
    Sum.inl rest ∈ support (Q := Q) code ↔ rest <:+ code := by
  classical
  simp [support, List.mem_tails]

omit [Inhabited Γ] [Inhabited Q] in
@[simp] theorem inr_mem_support (code : List (TM0.Stmt Γ)) (q : Q) :
    Sum.inr q ∈ support code := by
  classical
  simp [support]

omit [Inhabited Γ] in
theorem machine_supports (M : TM0.Machine Γ Q) (code : List (TM0.Stmt Γ)) :
    TM0.Supports (machine M) (support (Q := Q) code : Set (State Γ Q)) := by
  constructor
  · exact inr_mem_support code (default : Q)
  · intro q a q' s hs hq
    cases q with
    | inl rest =>
      cases rest with
      | nil =>
        simp only [machine, Option.mem_def, Option.some.injEq] at hs
        cases hs
        exact inr_mem_support code default
      | cons op rest =>
        simp only [machine, Option.mem_def, Option.some.injEq] at hs
        cases hs
        obtain ⟨pre, hpre⟩ := (inl_mem_support code _).mp hq
        apply (inl_mem_support code rest).mpr
        exact ⟨pre ++ [s], by simpa only [List.append_assoc, List.singleton_append] using hpre⟩
    | inr q =>
      obtain ⟨⟨r, op⟩, _, heq⟩ := Option.map_eq_some_iff.mp hs
      cases heq
      exact inr_mem_support code r

/-- Genuinely finite control for each initialized machine. -/
abbrev Control (code : List (TM0.Stmt Γ)) := ↥(support (Q := Q) code)

instance (code : List (TM0.Stmt Γ)) : Fintype (Control (Q := Q) code) :=
  inferInstanceAs (Fintype ↥(support (Q := Q) code))

def start (code : List (TM0.Stmt Γ)) : Control (Q := Q) code :=
  ⟨.inl code, (inl_mem_support code code).mpr ⟨[], rfl⟩⟩

instance (code : List (TM0.Stmt Γ)) : Inhabited (Control (Q := Q) code) := ⟨start code⟩

section Restrict
variable (code : List (TM0.Stmt Γ))

def restrictState (q : State Γ Q) : Control (Q := Q) code := by
  classical
  exact if h : q ∈ support code then ⟨q, h⟩ else default

omit [Inhabited Γ] [Inhabited Q] in
private theorem restrictState_val (q : State Γ Q) (hq : q ∈ support code) :
    (restrictState code q).val = q := by simp [restrictState, hq]

def alphabetId : PointedMap Γ Γ := ⟨id, rfl⟩

/-- Restriction changes no tape operations and cannot leave the closed support. -/
def finiteMachine (M : TM0.Machine Γ Q) : TM0.Machine Γ (Control (Q := Q) code) :=
  (machine M).map alphabetId alphabetId (restrictState code) Subtype.val

def runBlank (M : TM0.Machine Γ Q) : Part (TM0.Cfg Γ (Control (Q := Q) code)) :=
  eval (TM0.step (finiteMachine code M)) ⟨start code, Tape.mk₁ []⟩

theorem runBlank_iff (M : TM0.Machine Γ Q) :
    (runBlank code M).Dom ↔
    (eval (TM0.step (machine M)) ⟨.inl code, Tape.mk₁ []⟩).Dom := by
  have hstep := TM0.Machine.map_step (machine M) alphabetId alphabetId
    (restrictState code) Subtype.val (fun _ => rfl) (restrictState_val code)
  have hsim : Respects (TM0.step (machine M)) (TM0.step (finiteMachine code M))
      (fun a b => a.q ∈ support code ∧ TM0.Cfg.map alphabetId (restrictState code) a = b) := by
    intro c _ h
    rcases h with ⟨hc, rfl⟩
    cases he : TM0.step (machine M) c with
    | none =>
      change TM0.step (finiteMachine code M) _ = none
      rw [finiteMachine, ← hstep c hc, he]
      rfl
    | some c' =>
      refine ⟨_, ⟨TM0.step_supports _ (machine_supports M code) he hc, rfl⟩,
        Relation.TransGen.single ?_⟩
      change TM0.step (finiteMachine code M) _ = some _
      rw [finiteMachine, ← hstep c hc, he]
      rfl
  apply tr_eval_dom hsim
  refine ⟨(start code).property, ?_⟩
  change TM0.Cfg.mk (restrictState code (.inl code)) ((Tape.mk₁ []).map alphabetId) = _
  rw [Tape.map_mk₁]
  apply congrArg₂ TM0.Cfg.mk
  · apply Subtype.ext
    exact restrictState_val code _ (start (Q := Q) code).property
  · rfl

end Restrict

/-- Finite-control blank-start version of the original input machine. -/
theorem finite_blank_halting_iff (M : TM0.Machine Γ Q) (word : List Γ) :
    (runBlank (program word) M).Dom ↔
    (eval (TM0.step M) ⟨default, Tape.mk₁ word⟩).Dom :=
  (runBlank_iff (program word) M).trans (blank_halting_iff M word)

/-- The standard TM0 initial-state API also starts the initializer, not the
underlying machine directly. Its input word really is empty. -/
theorem eval_blank_iff (M : TM0.Machine Γ Q) (word : List Γ) :
    (TM0.eval (finiteMachine (program word) M) []).Dom ↔ (TM0.eval M word).Dom :=
  finite_blank_halting_iff M word

end

end PeriodicDomino.Internal.HaltingToTiling.BlankInitializer
