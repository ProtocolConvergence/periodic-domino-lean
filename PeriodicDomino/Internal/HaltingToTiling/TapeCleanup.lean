module

/-
A local, total, five-state cleanup machine. The tape has a finite contiguous
visited interval, with exactly one origin marker. The machine seeks its left
boundary, erases to the right boundary while retaining the origin marker,
returns to that marker, erases it, and remains quiescent.

Located runs certify the absolute return position, not merely a blank tape.
MarkedTape and MarkedSimulation establish preservation of this invariant.
-/
public import PeriodicDomino.Internal.HaltingToTiling.LocatedMachine
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.TapeCleanup

open Turing StateTransition

/-- `none` is unvisited blank. A visited cell carries its origin bit and symbol. -/
abbrev Cell (Γ : Type) := Option (Bool × Γ)

-- The enum Fintype derivation rewrites through List-to-Multiset coercions.
set_option backward.isDefEq.respectTransparency false in
inductive Phase
  | seek | erase | advance | back | done
  deriving DecidableEq, Inhabited, Fintype

variable {Γ : Type} [Inhabited Γ]

/-- Retain only the origin marker during the rightward erasing sweep. -/
def erased (a : Bool × Γ) : Cell Γ := if a.1 then some (true, default) else none

def machine : TM0.Machine (Cell Γ) Phase
  | .seek, none => some (.erase, .move .right)
  | .seek, some _ => some (.seek, .move .left)
  | .erase, none => some (.back, .move .left)
  | .erase, some a => some (.advance, .write (erased a))
  | .advance, _ => some (.erase, .move .right)
  | .back, some (true, _) => some (.done, .write none)
  | .back, _ => some (.back, .move .left)
  | .done, a => some (.done, .write a)

abbrev runStep := LocatedMachine.step (machine (Γ := Γ))

/-- The cleanup transition table is total, even on malformed configurations. -/
theorem machine_total (q : Phase) (a : Cell Γ) : ∃ next, machine q a = some next := by
  cases q <;> cases a with
  | none => exact ⟨_, rfl⟩
  | some a => rcases a with ⟨b, a⟩; cases b <;> exact ⟨_, rfl⟩

/-- No movement or tape change is possible after the final state. -/
theorem done_fixed (p : ℤ) (t : Tape (Cell Γ)) :
    runStep (p, ⟨.done, t⟩) = some (p, ⟨.done, t⟩) := by
  simp [runStep, LocatedMachine.step, machine, LocatedMachine.displacement,
    BlankInitializer.act]

omit [Inhabited Γ] in
private theorem mk_append_blanks (l : List (Cell Γ)) (n : ℕ) :
    ListBlank.mk (l ++ List.replicate n none) = ListBlank.mk l :=
  Quotient.sound' (Or.inr ⟨n, rfl⟩)

omit [Inhabited Γ] in
@[simp] private theorem mk_blanks (n : ℕ) :
    ListBlank.mk (List.replicate n (none : Cell Γ)) = ListBlank.mk [] :=
  mk_append_blanks [] n

omit [Inhabited Γ] in
@[simp] private theorem mk_blank : ListBlank.mk [(none : Cell Γ)] = ListBlank.mk [] :=
  mk_blanks 1

omit [Inhabited Γ] in
@[simp] theorem default_cell : (default : Cell Γ) = none := rfl

@[simp] private theorem add_neg_one (p : ℤ) : p + -1 = p - 1 := rfl

/-- Seek left through visited cells, then reenter the interval at its left end. -/
theorem seek_left (left : List (Bool × Γ)) (a : Bool × Γ) (right : List (Cell Γ)) (p : ℤ) :
    Reaches runStep (p, ⟨.seek, Tape.mk₂ (left.map some) (some a :: right)⟩)
      (p - left.length, ⟨.erase, Tape.mk₁ (left.reverse.map some ++ some a :: right)⟩) := by
  induction left generalizing a right p with
  | nil =>
    apply Relation.ReflTransGen.head
      (b := (p - 1, ⟨.seek, Tape.mk₂ [] (none :: some a :: right)⟩))
    · simp [runStep, LocatedMachine.step, machine, LocatedMachine.displacement,
        BlankInitializer.act, Tape.mk₂, Tape.move_left_mk']
    · apply Relation.ReflTransGen.single
      simp [runStep, LocatedMachine.step, machine, LocatedMachine.displacement,
        BlankInitializer.act, Tape.mk₂, Tape.mk₁, Tape.move_right_mk']
  | cons b left ih =>
    apply Relation.ReflTransGen.head
      (b := (p - 1, ⟨.seek, Tape.mk₂ (left.map some) (some b :: some a :: right)⟩))
    · simp [runStep, LocatedMachine.step, machine, LocatedMachine.displacement,
        BlankInitializer.act, Tape.mk₂, Tape.move_left_mk']
    · convert ih b (some a :: right) (p - 1) using 1
      simp [List.reverse_cons, List.map_append, List.append_assoc]
      ring_nf
      rfl

/-- Erase one visited cell and advance; the next phase again scans the tape. -/
theorem erase_one (left : List (Cell Γ)) (a : Bool × Γ) (right : List (Cell Γ)) (p : ℤ) :
    Reaches runStep (p, ⟨.erase, Tape.mk₂ left (some a :: right)⟩)
      (p + 1, ⟨.erase, Tape.mk₂ (erased a :: left) right⟩) := by
  apply Relation.ReflTransGen.head
    (b := (p, ⟨.advance, Tape.mk₂ left (erased a :: right)⟩))
  · simp [runStep, LocatedMachine.step, machine, LocatedMachine.displacement,
      BlankInitializer.act, Tape.mk₂, Tape.write_mk']
  · apply Relation.ReflTransGen.single
    simp [runStep, LocatedMachine.step, machine, LocatedMachine.displacement,
      BlankInitializer.act, Tape.mk₂, Tape.move_right_mk']

theorem erase_right (word : List (Bool × Γ)) (left : List (Cell Γ)) (p : ℤ) :
    Reaches runStep (p, ⟨.erase, Tape.mk₂ left (word.map some)⟩)
      (p + word.length, ⟨.erase, Tape.mk₂ (word.reverse.map erased ++ left) []⟩) := by
  induction word generalizing left p with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.nil_append, List.length_nil,
      Int.natCast_zero, add_zero]
    exact Relation.ReflTransGen.refl
  | cons a word ih =>
    apply (erase_one left a (word.map some) p).trans
    convert ih (erased a :: left) (p + 1) using 1
    simp [List.reverse_cons, List.map_append, List.append_assoc]
    ring_nf
    rfl

/-- Starting immediately right of erased cells, find and remove the origin.
The returned integer position is part of the conclusion. -/
theorem back_to_origin (n : ℕ) (p : ℤ) :
    Reaches₁ runStep
      (p, ⟨.back, Tape.mk₂ (List.replicate n none ++ [some (true, default)]) []⟩)
      (p - (n + 1), ⟨.done, Tape.mk₁ ([] : List (Cell Γ))⟩) := by
  induction n generalizing p with
  | zero =>
    apply Relation.TransGen.head
      (b := (p - 1, ⟨.back, Tape.mk₁ [some (true, default)]⟩))
    · simp [runStep, LocatedMachine.step, machine, LocatedMachine.displacement,
        BlankInitializer.act, Tape.mk₂, Tape.mk₁, Tape.move_left_mk']
    · apply Relation.TransGen.single
      simp [runStep, LocatedMachine.step, machine, LocatedMachine.displacement,
        BlankInitializer.act, Tape.mk₂, Tape.mk₁, Tape.write_mk']
  | succ n ih =>
    apply Relation.TransGen.head
      (b := (p - 1, ⟨.back, Tape.mk₂ (List.replicate n none ++ [some (true, default)]) []⟩))
    · simp [runStep, LocatedMachine.step, machine, LocatedMachine.displacement,
        BlankInitializer.act, Tape.mk₂, Tape.move_left_mk', List.replicate_succ]
    · convert ih (p - 1) using 1
      simp
      ring_nf
      rfl

/-- A contiguous marked interval, with exactly one origin marker. -/
def interval (pre : List Γ) (a : Γ) (post : List Γ) : List (Bool × Γ) :=
  pre.map (fun x => (false, x)) ++ (true, a) :: post.map (fun x => (false, x))

/-- Flags record a unique origin, independently of the stored symbols. -/
def OriginFlags (word : List (Bool × Γ)) (before after : ℕ) : Prop :=
  word.map Prod.fst = List.replicate before false ++ [true] ++ List.replicate after false

private theorem erased_flags (word : List (Bool × Γ)) (k l : ℕ)
    (h : OriginFlags word k l) :
    word.reverse.map erased =
      List.replicate l none ++ [some (true, default)] ++ List.replicate k none := by
  change word.reverse.map (fun a => if a.1 then some (true, (default : Γ)) else none) = _
  have hm := congrArg (fun bs : List Bool =>
    bs.reverse.map (fun b => if b then some (true, (default : Γ)) else none)) h
  simpa [List.reverse_append, List.reverse_cons, List.map_append, List.map_map,
    Function.comp_def, List.append_assoc] using hm

/-- Complete cleanup from the left end of a uniquely marked interval. -/
theorem erase_flags (word : List (Bool × Γ)) (k l : ℕ)
    (h : OriginFlags word k l) (p : ℤ) :
    Reaches runStep (p, ⟨.erase, Tape.mk₁ (word.map some)⟩)
      (p + k, ⟨.done, Tape.mk₁ ([] : List (Cell Γ))⟩) := by
  have hlen : word.length = k + (l + 1) := by
    simpa [List.length_append, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      using congrArg List.length h
  have he := erase_right word [] p
  simp only [List.append_nil, erased_flags word k l h, Tape.mk₂, mk_append_blanks] at he
  apply he.trans
  have hb := back_to_origin (Γ := Γ) l (p + word.length)
  -- At the right blank boundary, `erase` and `back` take the same left step.
  have hs : runStep (Γ := Γ)
      (p + word.length, ⟨.erase, Tape.mk₂ (List.replicate l none ++ [some (true, default)]) []⟩) =
      runStep (p + word.length, ⟨.back, Tape.mk₂ (List.replicate l none ++ [some (true, default)]) []⟩) := rfl
  have ht := ((reaches₁_eq hs).mpr hb).to_reflTransGen
  convert ht using 1 <;> simp [hlen, Tape.mk₂]
  omega

theorem erase_interval (pre post : List Γ) (a : Γ) (p : ℤ) :
    Reaches runStep (p, ⟨.erase, Tape.mk₁ ((interval pre a post).map some)⟩)
      (p + pre.length, ⟨.done, Tape.mk₁ ([] : List (Cell Γ))⟩) := by
  apply erase_flags _ pre.length post.length
  simp [OriginFlags, interval, List.map_append, List.map_map,
    Function.comp_def, List.map_const']

end PeriodicDomino.Internal.HaltingToTiling.TapeCleanup
