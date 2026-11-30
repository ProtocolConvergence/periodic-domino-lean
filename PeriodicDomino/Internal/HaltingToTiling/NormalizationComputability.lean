module

/-
Uniform finite descriptions of quiescent normalization. State codings are
structural, not selected afresh for input-dependent finite subtypes. The source
initial label is explicit; in particular a prefix interpreter must start at
its prefix root, not at the ambient sum type's default label.
-/
public import PeriodicDomino.Internal.HaltingToTiling.QuiescentSource

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.NormalizationComputability

open Turing StateTransition TapeCleanup QuiescentNormalization

variable {Γ Q : Type}

noncomputable instance : Primcodable Phase :=
  Primcodable.ofEquiv (Fin (Fintype.card Phase)) (Fintype.equivFin Phase)

instance [Primcodable Q] : Primcodable (MarkedSimulation.State Q) :=
  Primcodable.ofEquiv (Q ⊕ Q) MarkedSimulation.stateEquiv

def stateEquiv : State Q ≃ Option (MarkedSimulation.State Q ⊕ Phase) where
  toFun | .init => none | .sim q => some (.inl q) | .clean p => some (.inr p)
  invFun | none => .init | some (.inl q) => .sim q | some (.inr p) => .clean p
  left_inv s := by cases s <;> rfl
  right_inv s := by cases s with
    | none => rfl
    | some s => cases s <;> rfl

noncomputable instance [Primcodable Q] : Primcodable (State Q) :=
  Primcodable.ofEquiv _ stateEquiv

instance [Fintype Γ] : Fintype (TM0.Stmt Γ) :=
  Fintype.ofEquiv (Bool ⊕ Γ) BlankInitializer.instructionEquiv.symm

variable [Inhabited Γ] [Inhabited Q]

/-- Override only the source's initial label, leaving its transition function
unchanged. No computational choice of a source-dependent coding is made. -/
def machineAt (M : TM0.Machine Γ Q) (start : Q) : TM0.Machine (Cell Γ) (State Q) :=
  @QuiescentNormalization.machine Γ Q _ ⟨start⟩ M

theorem machineAt_total (M : TM0.Machine Γ Q) (start : Q) (q : State Q) (a : Cell Γ) :
    ∃ next, machineAt M start q a = some next := by
  exact @QuiescentNormalization.machine_total Γ Q _ ⟨start⟩ M q a

theorem machineAt_correct (M : TM0.Machine Γ Q) (start : Q) :
    Reaches (LocatedMachine.step (machineAt M start)) initial final ↔
      (eval (TM0.step M) ⟨start, Tape.mk₁ []⟩).Dom := by
  exact @QuiescentNormalization.reaches_final_iff Γ Q _ ⟨start⟩ M

section Coding
variable [Primcodable Γ] [Primcodable Q] [Fintype Γ]

omit [Inhabited Q] in
private theorem primrec_run : Primrec (MarkedSimulation.State.run : Q → MarkedSimulation.State Q) :=
  (Primrec.of_equiv_symm (e := MarkedSimulation.stateEquiv)).comp Primrec.sumInl

omit [Inhabited Q] in
private theorem primrec_arrive : Primrec (MarkedSimulation.State.arrive : Q → MarkedSimulation.State Q) :=
  (Primrec.of_equiv_symm (e := MarkedSimulation.stateEquiv)).comp Primrec.sumInr

omit [Inhabited Q] in
private theorem primrec_sim : Primrec (State.sim : MarkedSimulation.State Q → State Q) :=
  (Primrec.of_equiv_symm (e := stateEquiv)).comp (Primrec.option_some.comp Primrec.sumInl)

omit [Inhabited Q] in
private theorem primrec_clean : Primrec (State.clean : Phase → State Q) :=
  (Primrec.of_equiv_symm (e := stateEquiv)).comp (Primrec.option_some.comp Primrec.sumInr)

/-- Infinite encodable source label types are allowed; only the alphabet is
finite. Thus prefix-suffix labels can be used directly. -/
theorem primrec_tracking (M : TM0.Machine Γ Q) (hM : Primrec₂ M) :
    Primrec₂ (MarkedSimulation.machine M) := by
  open Primrec in
  have ht : Primrec (fun p : Cell Γ × (Q × TM0.Stmt Γ) =>
      match p.2.2 with
      | .write x => (MarkedSimulation.State.run p.2.1,
          TM0.Stmt.write (some ((MarkedTape.visit p.1).1, x)))
      | .move d => (MarkedSimulation.State.arrive p.2.1, TM0.Stmt.move d)) := by
    have hc : Primrec (fun p : Cell Γ × (Q × TM0.Stmt Γ) =>
        _root_.cond (match p.2.2 with | .move _ => true | .write _ => false)
          (MarkedSimulation.State.arrive p.2.1) (MarkedSimulation.State.run p.2.1)) := cond
      ((Primrec.dom_finite (fun op : TM0.Stmt Γ => match op with | .move _ => true | .write _ => false)).comp (snd.comp snd))
      (primrec_arrive.comp (fst.comp snd)) (primrec_run.comp (fst.comp snd))
    have ha : Primrec (fun p : Cell Γ × (Q × TM0.Stmt Γ) =>
        match p.2.2 with
        | .move d => (TM0.Stmt.move d : TM0.Stmt (Cell Γ))
        | .write x => .write (some ((MarkedTape.visit p.1).1, x))) := (Primrec.dom_finite (fun p : Cell Γ × TM0.Stmt Γ =>
      match p.2 with
      | .move d => (TM0.Stmt.move d : TM0.Stmt (Cell Γ))
      | .write x => .write (some ((MarkedTape.visit p.1).1, x)))).comp
        (fst.pair (snd.comp snd))
    exact (hc.pair ha).of_eq (fun ⟨a, q, op⟩ => by cases op <;> rfl)
  have hr : Primrec₂ (fun q a => MarkedSimulation.machine M (.run q) a) :=
    (option_map (hM.comp fst ((Primrec.dom_finite MarkedTape.forget).comp snd))
      (ht.comp ((snd.comp fst).pair snd)).to₂).to₂
  have ha : Primrec₂ (fun q a => MarkedSimulation.machine M (.arrive q) a) :=
    (option_some.comp ((primrec_run.comp fst).pair
      ((Primrec.dom_finite (fun a : Cell Γ => TM0.Stmt.write (some (MarkedTape.visit a)))).comp snd))).to₂
  exact (sumCasesOn ((Primrec.of_equiv (e := MarkedSimulation.stateEquiv)).comp fst)
    (hr.comp snd (snd.comp fst)).to₂
    (ha.comp snd (snd.comp fst)).to₂).to₂.of_eq (fun q a => by cases q <;> rfl)

/-- Uniform in the chosen initial label as well as the queried row and symbol. -/
theorem primrec_machineAt (M : TM0.Machine Γ Q) (hM : Primrec₂ M) :
    Primrec (fun p : Q × State Q × Cell Γ => machineAt M p.1 p.2.1 p.2.2) := by
  open Primrec in
  have hs : Primrec₂ (fun q a => machineAt M default (.sim q) a) :=
    (option_casesOn (primrec_tracking M hM)
      (option_some.comp ((const (State.clean Phase.seek)).pair (BlankInitializer.primrec_write.comp snd)))
      (option_some.comp ((primrec_sim.comp (fst.comp snd)).pair (snd.comp snd))).to₂).to₂.of_eq
        (fun q a => by cases h : MarkedSimulation.machine M q a with
          | none => simp [machineAt, QuiescentNormalization.machine, h]
          | some p => rcases p with ⟨q', op⟩; simp [machineAt, QuiescentNormalization.machine, h])
  have hc : Primrec₂ (fun q a => machineAt M default (.clean q) a) :=
    (Primrec.dom_finite (fun p : Phase × Cell Γ => machineAt M default (.clean p.1) p.2)).to₂
  exact (option_casesOn
    ((Primrec.of_equiv (e := stateEquiv)).comp (fst.comp snd))
    (option_some.comp ((primrec_sim.comp (primrec_run.comp fst)).pair
      (const (TM0.Stmt.write (some (true, (default : Γ)))))))
    (sumCasesOn snd
      (hs.comp snd (snd.comp (snd.comp (fst.comp fst)))).to₂
      (hc.comp snd (snd.comp (snd.comp (fst.comp fst)))).to₂).to₂).of_eq
        (fun ⟨start, q, a⟩ => by cases q <;> rfl)

end Coding

/-- A simultaneous write and optional move; `none` means stay, `false` left,
`true` right. This is the total transition format used by machine tiles. -/
def expand (a : Cell Γ) : TM0.Stmt (Cell Γ) → Cell Γ × Option Bool
  | .write b => (b, none)
  | .move .left => (a, some false)
  | .move .right => (a, some true)

def command (M : TM0.Machine Γ Q) (start : Q) (q : State Q) (a : Cell Γ) :
    State Q × Cell Γ × Option Bool :=
  let v := (machineAt M start q a).getD (q, .write a)
  (v.1, expand a v.2)

def runCommand (cmd : State Q × Cell Γ × Option Bool)
    (c : LocatedMachine.Cfg (Cell Γ) (State Q)) : LocatedMachine.Cfg (Cell Γ) (State Q) :=
  let t := c.2.Tape.write cmd.2.1
  match cmd.2.2 with
  | none => (c.1, ⟨cmd.1, t⟩)
  | some false => (c.1 - 1, ⟨cmd.1, t.move .left⟩)
  | some true => (c.1 + 1, ⟨cmd.1, t.move .right⟩)

/-- The default in `getD` is never used: the total write/move/stay command is
exactly one normalized TM0 step, including absolute displacement. -/
theorem step_eq_command (M : TM0.Machine Γ Q) (start : Q)
    (c : LocatedMachine.Cfg (Cell Γ) (State Q)) :
    LocatedMachine.step (machineAt M start) c =
      some (runCommand (command M start c.2.q c.2.Tape.head) c) := by
  obtain ⟨⟨q, op⟩, he⟩ := machineAt_total M start c.2.q c.2.Tape.head
  cases op with
  | write b => simp [command, expand, runCommand, LocatedMachine.step, he,
      LocatedMachine.displacement, BlankInitializer.act]
  | move d => cases d <;> simp [command, expand, runCommand, LocatedMachine.step, he,
      LocatedMachine.displacement, BlankInitializer.act, sub_eq_add_neg]

noncomputable def states (qs : List Q) : List (State Q) :=
  .init :: (qs.flatMap (fun q => [.sim (.run q), .sim (.arrive q)]) ++
    (Finset.univ.toList : List Phase).map State.clean)

def Supported (qs : List Q) : State Q → Prop
  | .init => True
  | .clean _ => True
  | .sim (.run q) => q ∈ qs
  | .sim (.arrive q) => q ∈ qs

omit [Inhabited Q] in
@[simp] theorem mem_states (qs : List Q) (q : State Q) : q ∈ states qs ↔ Supported qs q := by
  cases q with
  | init => simp [states, Supported]
  | clean p => simp [states, Supported]
  | sim s => cases s <;> simp [states, Supported]

/-- Finite support is preserved by every row, including initialization and all
cleanup phases. The source's distinguished initial label is an explicit premise. -/
theorem supported_step (M : TM0.Machine Γ Q) (start : Q) (qs : List Q)
    (hstart : start ∈ qs)
    (hclosed : ∀ q ∈ qs, ∀ a v, M q a = some v → v.1 ∈ qs)
    (q q' : State Q) (a : Cell Γ) (op : TM0.Stmt (Cell Γ))
    (hq : Supported qs q) (he : machineAt M start q a = some (q', op)) :
    Supported qs q' := by
  cases q with
  | init =>
    simp only [machineAt, QuiescentNormalization.machine, Option.some.injEq, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩
    exact hstart
  | clean phase =>
    obtain ⟨⟨p, s⟩, _, hh⟩ := Option.map_eq_some_iff.mp he
    cases hh
    trivial
  | sim s =>
    cases s with
    | arrive r =>
      simp only [machineAt, QuiescentNormalization.machine, MarkedSimulation.machine,
        Option.some.injEq, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩
      exact hq
    | run r =>
      cases ht : M r (MarkedTape.forget a) with
      | none =>
        simp only [machineAt, QuiescentNormalization.machine, MarkedSimulation.machine,
          ht, Option.map_none, Option.some.injEq, Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl⟩
        trivial
      | some v =>
        rcases v with ⟨r', s⟩
        have hr := hclosed r hq (MarkedTape.forget a) (r', s) ht
        cases s <;>
          simp only [machineAt, QuiescentNormalization.machine, MarkedSimulation.machine,
            ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he <;>
          rcases he with ⟨rfl, rfl⟩ <;> exact hr

variable [Fintype Γ]

/-- A finite table of total write/move/stay rows in structural label encodings. -/
noncomputable def table (M : TM0.Machine Γ Q) (start : Q) (qs : List Q) :
    List (State Q × Cell Γ × (State Q × Cell Γ × Option Bool)) :=
  (states qs).flatMap fun q => (Finset.univ.toList : List (Cell Γ)).map fun a =>
    (q, a, command M start q a)

theorem mem_table (M : TM0.Machine Γ Q) (start : Q) (qs : List Q)
    (q : State Q) (a : Cell Γ) (v : State Q × Cell Γ × Option Bool) :
    (q, a, v) ∈ table M start qs ↔ Supported qs q ∧ command M start q a = v := by
  classical
  simp only [table, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and, Prod.mk.injEq, mem_states]
  aesop

/-- The table contains a row for every supported state and every symbol. -/
theorem table_total (M : TM0.Machine Γ Q) (start : Q) (qs : List Q)
    (q : State Q) (a : Cell Γ) (hq : Supported qs q) :
    ∃ v, (q, a, v) ∈ table M start qs :=
  ⟨command M start q a, (mem_table M start qs q a _).mpr ⟨hq, rfl⟩⟩

/-- Quiescence is a stored row, not an implicit idle convention. -/
theorem final_row (M : TM0.Machine Γ Q) (start : Q) (qs : List Q) (a : Cell Γ) :
    (State.clean Phase.done, a, (State.clean Phase.done, a, none)) ∈ table M start qs := by
  apply (mem_table M start qs _ _ _).mpr
  exact ⟨trivial, rfl⟩

theorem table_closed (M : TM0.Machine Γ Q) (start : Q) (qs : List Q)
    (hstart : start ∈ qs)
    (hclosed : ∀ q ∈ qs, ∀ a v, M q a = some v → v.1 ∈ qs)
    (q : State Q) (a : Cell Γ) (v : State Q × Cell Γ × Option Bool)
    (h : (q, a, v) ∈ table M start qs) : Supported qs v.1 := by
  obtain ⟨hq, rfl⟩ := (mem_table M start qs q a v).mp h
  obtain ⟨⟨r, op⟩, he⟩ := machineAt_total M start q a
  simpa only [command, he, Option.getD_some] using
    supported_step M start qs hstart hclosed q r a op hq he

section CodingTables
variable [Primcodable Γ] [Primcodable Q]

theorem primrec_command (M : TM0.Machine Γ Q) (hM : Primrec₂ M) :
    Primrec (fun p : Q × State Q × Cell Γ => command M p.1 p.2.1 p.2.2) := by
  open Primrec in
  have hv := option_getD.comp (primrec_machineAt M hM)
    ((fst.comp snd).pair (BlankInitializer.primrec_write.comp (snd.comp snd)))
  exact (fst.comp hv).pair
    ((Primrec.dom_finite (fun p : Cell Γ × TM0.Stmt (Cell Γ) => expand p.1 p.2)).comp
      ((snd.comp snd).pair (snd.comp hv)))

omit [Inhabited Q] in
theorem primrec_states : Primrec (states (Q := Q)) := by
  open Primrec in
  exact list_cons.comp (const State.init)
    (list_append.comp (list_flatMap Primrec.id
      (list_cons.comp (primrec_sim.comp (primrec_run.comp snd))
        (list_cons.comp (primrec_sim.comp (primrec_arrive.comp snd)) (const []))).to₂)
      (const _))

theorem primrec_table (M : TM0.Machine Γ Q) (hM : Primrec₂ M) :
    Primrec (fun p : Q × List Q => table M p.1 p.2) := by
  open Primrec in
  exact list_flatMap (primrec_states.comp snd)
    (list_map (const (Finset.univ.toList : List (Cell Γ)))
      ((snd.comp fst).pair (snd.pair
        ((primrec_command M hM).comp
          ((fst.comp (fst.comp fst)).pair ((snd.comp fst).pair snd))))).to₂).to₂

end CodingTables
end PeriodicDomino.Internal.HaltingToTiling.NormalizationComputability
