module

/-
The finite visited-interval/origin invariant needed by TapeCleanup. It is
preserved by symbol writes and by moves followed by marking the arriving cell.
Marker operations preserve the projected TM0 tape and need no global scan.
-/
public import PeriodicDomino.Internal.HaltingToTiling.TapeCleanup

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.MarkedTape

open Turing StateTransition TapeCleanup

variable {Γ : Type} [Inhabited Γ]

/-- Erase auxiliary information when interpreting a simulated tape. -/
def forget : PointedMap (Cell Γ) Γ := ⟨fun a => a.elim default Prod.snd, rfl⟩

def visit (a : Cell Γ) : Bool × Γ := a.getD (false, default)

def mark (t : Tape (Cell Γ)) : Tape (Cell Γ) := t.write (some (visit t.head))

def write (x : Γ) (t : Tape (Cell Γ)) : Tape (Cell Γ) :=
  t.write (some ((visit t.head).1, x))

def move (d : Dir) (t : Tape (Cell Γ)) : Tape (Cell Γ) := mark (t.move d)

theorem forget_mark (t : Tape (Cell Γ)) : (mark t).map forget = t.map forget := by
  rw [mark, Tape.map_write]
  have he : forget (some (visit t.head)) = (t.map forget).head := by
    cases h : t.head <;> simp [forget, visit, h, Tape.map]
  rw [he, Tape.write_self]

theorem forget_write (x : Γ) (t : Tape (Cell Γ)) :
    (write x t).map forget = (t.map forget).write x := by
  rw [write, Tape.map_write]
  rfl

theorem forget_move (d : Dir) (t : Tape (Cell Γ)) :
    (move d t).map forget = (t.map forget).move d := by
  rw [move, forget_mark, Tape.map_move]

/-- All visited cells form one finite interval; the unique origin's absolute
coordinate is zero. The current cell is visited. Left lists are nearest-first. -/
def Valid (p : ℤ) (t : Tape (Cell Γ)) : Prop :=
  ∃ (left : List (Bool × Γ)) (a : Bool × Γ) (right : List (Bool × Γ)) (k l : ℕ),
    t = Tape.mk₂ (left.map some) (some a :: right.map some) ∧
    OriginFlags (left.reverse ++ a :: right) k l ∧ p - left.length + k = 0

theorem valid_initial : Valid 0 (Tape.mk₁ [some (true, (default : Γ))]) :=
  ⟨[], (true, default), [], 0, 0, rfl, rfl, rfl⟩

omit [Inhabited Γ] in
theorem valid_head {p : ℤ} {t : Tape (Cell Γ)} (h : Valid p t) : ∃ a, t.head = some a := by
  obtain ⟨left, a, right, k, l, rfl, _, _⟩ := h
  exact ⟨a, rfl⟩

theorem valid_write {p : ℤ} {t : Tape (Cell Γ)} (h : Valid p t) (x : Γ) :
    Valid p (write x t) := by
  obtain ⟨left, ⟨b, a⟩, right, k, l, rfl, hf, hp⟩ := h
  refine ⟨left, (b, x), right, k, l, ?_, ?_, hp⟩
  · simp [write, visit, Tape.mk₂, Tape.write_mk']
  · simpa [OriginFlags, List.map_append] using hf

private theorem mark_move_right (left : List (Bool × Γ)) (a : Bool × Γ)
    (right : List (Bool × Γ)) :
    move .right (Tape.mk₂ (left.map some) (some a :: right.map some)) =
      match right with
      | [] => Tape.mk₂ ((a :: left).map some) [some (false, default)]
      | b :: rest => Tape.mk₂ ((a :: left).map some) (some b :: rest.map some) := by
  cases right <;> simp [move, mark, visit, Tape.mk₂, Tape.move_right_mk', Tape.write_mk']

private theorem mark_move_left (left : List (Bool × Γ)) (a : Bool × Γ)
    (right : List (Bool × Γ)) :
    move .left (Tape.mk₂ (left.map some) (some a :: right.map some)) =
      match left with
      | [] => Tape.mk₂ [] (some (false, default) :: some a :: right.map some)
      | b :: rest => Tape.mk₂ (rest.map some) (some b :: some a :: right.map some) := by
  cases left <;> simp [move, mark, visit, Tape.mk₂, Tape.move_left_mk', Tape.write_mk']

/-- Movement can grow the visited interval by one cell but cannot create a
second origin or move the existing origin in absolute coordinates. -/
theorem valid_move {p : ℤ} {t : Tape (Cell Γ)} (h : Valid p t) (d : Dir) :
    Valid (p + LocatedMachine.displacement (TM0.Stmt.move (Γ := Cell Γ) d)) (move d t) := by
  obtain ⟨left, a, right, k, l, rfl, hf, hp⟩ := h
  cases d with
  | right =>
    rw [mark_move_right]
    cases right with
    | nil =>
      refine ⟨a :: left, (false, default), [], k, l + 1, rfl, ?_, ?_⟩
      · simpa [OriginFlags, List.reverse_cons, List.map_append, List.append_assoc,
          List.replicate_add] using congrArg (fun bs => bs ++ [false]) hf
      · simp only [LocatedMachine.displacement, List.length_cons, Int.natCast_add,
          Int.natCast_one] at *
        omega
    | cons b right =>
      refine ⟨a :: left, b, right, k, l, rfl, ?_, ?_⟩
      · simpa [OriginFlags, List.reverse_cons, List.append_assoc] using hf
      · simp only [LocatedMachine.displacement, List.length_cons, Int.natCast_add,
          Int.natCast_one] at *
        omega
  | left =>
    rw [mark_move_left]
    cases left with
    | nil =>
      refine ⟨[], (false, default), a :: right, k + 1, l, rfl, ?_, ?_⟩
      · simpa [OriginFlags, List.replicate_succ] using congrArg (List.cons false) hf
      · simp only [LocatedMachine.displacement, List.length_nil, Int.natCast_zero,
          sub_zero, Int.natCast_add, Int.natCast_one] at *
        omega
    | cons b left =>
      refine ⟨left, b, a :: right, k, l, rfl, ?_, ?_⟩
      · simpa [OriginFlags, List.reverse_cons, List.append_assoc] using hf
      · simp only [LocatedMachine.displacement, List.length_cons, Int.natCast_add,
          Int.natCast_one] at *
        omega

/-- All valid marked tapes clean up at the actual original position, not just
at an unspecified position on a blank tape. -/
theorem cleanup {p : ℤ} {t : Tape (Cell Γ)} (h : Valid p t) :
    Reaches runStep (p, ⟨.seek, t⟩) (0, ⟨.done, Tape.mk₁ []⟩) := by
  obtain ⟨left, a, right, k, l, rfl, hf, hp⟩ := h
  have hs := seek_left left a (right.map some) p
  have he := erase_flags (left.reverse ++ a :: right) k l hf (p - left.length)
  rw [hp] at he
  apply hs.trans
  simpa only [Reaches, List.map_append, List.map_cons] using he

end PeriodicDomino.Internal.HaltingToTiling.MarkedTape
