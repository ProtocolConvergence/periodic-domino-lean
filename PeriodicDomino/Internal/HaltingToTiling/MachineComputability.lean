module

/-
Primitive-recursive input coding for the fixed finite universal machine.
The selected program and finite alphabets are constants; all source dependence
is through the explicitly proved primitive-recursive input map.
-/
public import PeriodicDomino.Internal.HaltingToTiling.UniversalMachine
public import Mathlib.Computability.Reduce
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PeriodicDomino.Internal.HaltingToTiling.UniversalMachine

open Turing PartrecToTM2

/-- Fix a finite coding of the four stack symbols. -/
instance : Primcodable Γ' :=
  Primcodable.ofEquiv (Fin (Fintype.card Γ')) (Fintype.equivFin Γ')

instance : Fintype Alphabet := by
  letI : Finite Alphabet := alphabet_finite
  exact Fintype.ofFinite Alphabet

/-- These encodings are fixed independently of the source program. -/
instance : Primcodable Alphabet :=
  Primcodable.ofEquiv (Fin (Fintype.card Alphabet)) (Fintype.equivFin Alphabet)

instance : Primcodable Control :=
  Primcodable.ofEquiv (Fin (Fintype.card Control)) (Fintype.equivFin Control)

/-- Binary increment on least-significant-bit-first lists. The non-bit cases
are arbitrary: correctness below only uses canonical numeral encodings. -/
def incrementBits (l : List Γ') : List Γ' :=
  l.rec [Γ'.bit1] fun b bs ih =>
    if b = Γ'.bit1 then Γ'.bit0 :: ih else Γ'.bit1 :: bs

theorem primrec_incrementBits : Primrec incrementBits := by
  open Primrec in
  exact list_rec Primrec.id (const [Γ'.bit1])
    (ite (Primrec.eq.comp (fst.comp snd) (const Γ'.bit1))
      (list_cons.comp (const Γ'.bit0) (snd.comp (snd.comp snd)))
      (list_cons.comp (const Γ'.bit1) (fst.comp (snd.comp snd)))).to₂

private theorem increment_trPosNum (p : PosNum) :
    incrementBits (trPosNum p) = trPosNum p.succ := by
  induction p <;> simp_all [trPosNum, PosNum.succ, incrementBits]

private theorem increment_trNum (p : Num) :
    incrementBits (trNum p) = trNum p.succ := by
  cases p with
  | zero => rfl
  | pos p => exact increment_trPosNum p

theorem trNat_succ (n : ℕ) : trNat (n + 1) = incrementBits (trNat n) := by
  unfold trNat
  rw [Nat.cast_succ, Num.add_one, ← increment_trNum]

/-- Unary iteration of binary increment suffices for primitive recursiveness;
no efficiency bound or change to Mathlib's actual encoding is asserted. -/
theorem primrec_trNat : Primrec trNat := by
  have h := Primrec.nat_rec₁ ([] : List Γ')
    (primrec_incrementBits.comp Primrec.snd).to₂
  apply h.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simpa only [Nat.rec_add_one, ih] using (trNat_succ n).symm

/-- The exact stack-list translation used by the semantic adapter. -/
theorem primrec_trList : Primrec trList := by
  open Primrec in
  exact (list_rec Primrec.id (const [])
    (list_append.comp (primrec_trNat.comp (fst.comp snd))
      (list_cons.comp (const Γ'.cons) (snd.comp (snd.comp snd)))).to₂).of_eq
    (fun l => by induction l <;> simp_all [trList])

/-- Packing the input stack into a one-tape alphabet uses a map of finite
symbols, reverse, head, tail, and one cons. -/
theorem primrec_trInit :
    Primrec (TM2to1.trInit (Γ := fun _ => Γ') K'.main : List Γ' → List Alphabet) := by
  let embed : Γ' → Alphabet := fun a =>
    (false, Function.update (fun _ => none) K'.main (some a))
  let mark : Alphabet → Alphabet := fun a => (true, a.2)
  have hembed : Primrec embed := Primrec.dom_finite _
  have hmark : Primrec mark := Primrec.dom_finite _
  have hlist : Primrec (fun l : List Γ' => l.reverse.map embed) :=
    Primrec.list_map Primrec.list_reverse (hembed.comp Primrec.snd).to₂
  exact Primrec.list_cons.comp (hmark.comp (Primrec.list_headI.comp hlist))
    (Primrec.list_tail.comp hlist)

/-- Stronger than computability: the existing input map is primitive recursive. -/
theorem primrec_input : Primrec input :=
  primrec_trInit.comp (primrec_trList.comp
    (Primrec.list_cons.comp Primrec.encode (Primrec.const [])))

theorem computable_input : Computable input := primrec_input.to_comp

/-- Halting of this one fixed finite machine, with only its tape word varying. -/
def HaltsOn (tape : List Alphabet) : Prop :=
  (StateTransition.eval (TM0.step finiteMachine) ⟨controlStart, Tape.mk₁ tape⟩).Dom

theorem halting_manyOneReducible_machine :
    (fun c : Nat.Partrec.Code => (c.eval 0).Dom) ≤₀ HaltsOn :=
  ⟨input, computable_input, fun c => (finite_halting_iff c).symm⟩

/-- No decision procedure exists for this fixed finite machine's input language.
The separate MachineBoardCorrectness and MachineBoardComputability modules
complete the reduction to NW-periodic Wang tiles. -/
theorem haltsOn_not_computable : ¬ ComputablePred HaltsOn := by
  intro h
  exact ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible halting_manyOneReducible_machine h)

end PeriodicDomino.Internal.HaltingToTiling.UniversalMachine
