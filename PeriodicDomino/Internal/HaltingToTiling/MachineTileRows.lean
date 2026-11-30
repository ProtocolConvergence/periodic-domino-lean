module

/-
Geometric row semantics for the actual Figure 12 tiles. Adjacent rows shift
corner data one column right, whereas north/south edge signals stay in the
same column. A left transition therefore produces a north-signal frontier;
the next row merges that signal without taking another machine step.
-/
public import PeriodicDomino.Internal.HaltingToTiling.MachineTiles

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.MachineTileRows

open Turing MachineTiles

inductive Mode | corner | north deriving DecidableEq

/-- The finite tape prefix to the left of the head is in west-to-east order.
`row` is the geometric row coordinate, not a count of simulated commands. -/
structure Config (Γ Q : Type) where
  row : ℕ
  left : List Γ
  symbol : Γ
  right : List Γ
  state : Q
  mode : Mode

variable {Γ Q : Type}

def corners (c : Config Γ Q) : List (Corner Γ Q) :=
  plain c.left ++ [(c.symbol, if c.mode = .corner then some c.state else none)] ++ plain c.right

def north (c : Config Γ Q) : List (Option Q) :=
  quiet c.left ++ [if c.mode = .north then some c.state else none] ++ quiet c.right

variable [Inhabited Γ]

/-- Exact geometric joining of two finite rows. The width grows by one; this
is a finite staircase patch, not yet a forced square computation board. -/
def Fits (rows : List (Command Γ Q)) (c d : Config Γ Q) : Prop :=
  ∃ out south, Strip rows (corners c) (north c) none out south none ∧
    corners d = (default, none) :: out ∧ north d = south ++ [none] ∧ d.row = c.row + 1

inductive Advance (rows : List (Command Γ Q)) : Config Γ Q → Config Γ Q → Prop
  | stay {y : ℕ} {l r : List Γ} {a b : Γ} {q q' : Q}
      (h : (q, a, (q', b, none)) ∈ rows) :
      Advance rows ⟨y, l, a, r, q, .corner⟩ ⟨y + 1, default :: l, b, r, q', .corner⟩
  | right {y : ℕ} {l r : List Γ} {a b s : Γ} {q q' : Q}
      (h : (q, a, (q', b, some true)) ∈ rows) :
      Advance rows ⟨y, l, a, s :: r, q, .corner⟩
        ⟨y + 1, default :: (l ++ [b]), s, r, q', .corner⟩
  | left {y : ℕ} {l r : List Γ} {a b s : Γ} {q q' : Q}
      (h : (q, a, (q', b, some false)) ∈ rows) :
      Advance rows ⟨y, l ++ [s], a, r, q, .corner⟩
        ⟨y + 1, default :: l, s, b :: r, q', .north⟩
  | leftBoundary {y : ℕ} {r : List Γ} {a b : Γ} {q q' : Q}
      (h : (q, a, (q', b, some false)) ∈ rows) :
      Advance rows ⟨y, [], a, r, q, .corner⟩
        ⟨y + 1, [], default, b :: r, q', .north⟩
  | merge {y : ℕ} {l r : List Γ} {a : Γ} {q : Q} :
      Advance rows ⟨y, l, a, r, q, .north⟩
        ⟨y + 1, default :: l, a, r, q, .corner⟩

private theorem replicate_snoc (n : ℕ) :
    List.replicate n (none : Option Q) ++ [none] = none :: List.replicate n none := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- Every row transition is realized by actual Figure 12 tiles with matching
horizontal signals and the correct inter-row corner/signal shift. -/
theorem advance_fits {rows : List (Command Γ Q)} {c d : Config Γ Q}
    (h : Advance rows c d) : Fits rows c d := by
  cases h with
  | @stay y l r a b q q' h =>
    refine ⟨_, _, stay_strip h l r, ?_, ?_, rfl⟩
    · rfl
    · change List.replicate (l.length + 1) none ++ List.replicate 1 none ++
        List.replicate r.length none =
        (List.replicate l.length none ++ List.replicate 1 none ++
          List.replicate r.length none) ++ List.replicate 1 none
      simp only [← List.replicate_add]
      congr 1; omega
  | @right y l r a b s q q' h =>
    refine ⟨plain l ++ [(b, none), (s, some q')] ++ plain r,
      quiet l ++ [none, none] ++ quiet r, ?_, ?_, ?_, rfl⟩
    · simpa [corners, north, plain, quiet, List.replicate_succ, List.append_assoc] using right_strip h l r s
    · simp [corners, plain, List.map_append, List.append_assoc]
    · change List.replicate ((l ++ [b]).length + 1) none ++ List.replicate 1 none ++
        List.replicate r.length none =
        (List.replicate l.length none ++ List.replicate 2 none ++
          List.replicate r.length none) ++ List.replicate 1 none
      simp only [← List.replicate_add, List.length_append, List.length_singleton]
      congr 1; omega
  | @left y l r a b s q q' h =>
    refine ⟨_, _, left_strip h (l ++ [s]) r, ?_, ?_, rfl⟩
    · simp [corners, plain, List.map_append, List.append_assoc]
    · simp [north, quiet, List.replicate_succ, List.append_assoc, replicate_snoc]
  | @leftBoundary y r a b q q' h =>
    refine ⟨_, _, left_strip h [] r, ?_, ?_, rfl⟩
    · rfl
    · simp [north, quiet, List.replicate_succ, replicate_snoc]
  | @merge y l r a q =>
    refine ⟨_, _, merge_north_strip rows q a l r, ?_, ?_, rfl⟩
    · rfl
    · change List.replicate (l.length + 1) none ++ List.replicate 1 none ++
        List.replicate r.length none =
        (List.replicate l.length none ++ List.replicate 1 none ++
          List.replicate r.length none) ++ List.replicate 1 none
      simp only [← List.replicate_add]
      congr 1; omega

/-- Absolute tape coordinate is column minus row, as in the L-shaped layout. -/
def interpret (c : Config Γ Q) : LocatedMachine.Cfg Γ Q :=
  ((c.left.length : ℤ) - c.row, ⟨c.state, Tape.mk₂ c.left.reverse (c.symbol :: c.right)⟩)

/-- Semantics of the table's write/move/stay command on the represented tape. -/
def execute (v : Q × Γ × Option Bool) (c : LocatedMachine.Cfg Γ Q) : LocatedMachine.Cfg Γ Q :=
  let t := c.2.Tape.write v.2.1
  match v.2.2 with
  | none => (c.1, ⟨v.1, t⟩)
  | some false => (c.1 - 1, ⟨v.1, t.move .left⟩)
  | some true => (c.1 + 1, ⟨v.1, t.move .right⟩)

private theorem mk_append_blank (l : List Γ) :
    ListBlank.mk (l ++ [default]) = ListBlank.mk l :=
  Quotient.sound' (Or.inr ⟨1, rfl⟩)

theorem merge_interpret (y : ℕ) (l r : List Γ) (a : Γ) (q : Q) :
    interpret (⟨y + 1, default :: l, a, r, q, .corner⟩ : Config Γ Q) =
      interpret (⟨y, l, a, r, q, .north⟩ : Config Γ Q) := by
  simp [interpret, List.reverse_cons, Tape.mk₂, mk_append_blank]

/-- A merging row stutters; each other row performs exactly its stored machine
command. The geometric shifts preserve the absolute head coordinate. -/
theorem advance_semantics {rows : List (Command Γ Q)} {c d : Config Γ Q}
    (h : Advance rows c d) :
    (c.mode = .north ∧ interpret d = interpret c) ∨
    (∃ v, (c.state, c.symbol, v) ∈ rows ∧ interpret d = execute v (interpret c)) := by
  cases h with
  | stay h =>
    right
    refine ⟨_, h, ?_⟩
    simp [interpret, execute, Tape.mk₂, Tape.write_mk', List.reverse_cons, mk_append_blank]
  | right h =>
    right
    refine ⟨_, h, ?_⟩
    simp [interpret, execute, Tape.mk₂, Tape.write_mk', Tape.move_right_mk',
      List.reverse_cons, List.reverse_append, ← ListBlank.cons_mk, mk_append_blank]
    omega
  | left h =>
    right
    refine ⟨_, h, ?_⟩
    simp [interpret, execute, Tape.mk₂, Tape.write_mk', Tape.move_left_mk',
      List.reverse_cons, List.reverse_append, mk_append_blank]
    omega
  | leftBoundary h =>
    right
    refine ⟨_, h, ?_⟩
    simp [interpret, execute, Tape.mk₂, Tape.write_mk', Tape.move_left_mk']
    omega
  | merge =>
    left
    refine ⟨rfl, ?_⟩
    simp [interpret, List.reverse_cons, Tape.mk₂, mk_append_blank]

/-- Geometric facts needed to turn the staircase witness into a square:
rows and widths grow together, and the head column never moves west. -/
theorem advance_geometry {rows : List (Command Γ Q)} {c d : Config Γ Q}
    (h : Advance rows c d) : d.row = c.row + 1 ∧ c.left.length ≤ d.left.length ∧
      (corners d).length = (corners c).length + 1 := by
  cases h <;> simp [corners, plain]
  omega

theorem reaches_geometry {rows : List (Command Γ Q)} {c d : Config Γ Q}
    (h : Relation.ReflTransGen (Advance rows) c d) :
    c.row ≤ d.row ∧ c.left.length ≤ d.left.length ∧
      (corners d).length + c.row = (corners c).length + d.row := by
  induction h with
  | refl => exact ⟨le_rfl, le_rfl, rfl⟩
  | tail _ hs ih =>
    obtain ⟨hy, hx, hw⟩ := advance_geometry hs
    obtain ⟨hy', hx', hw'⟩ := ih
    exact ⟨by omega, by omega, by omega⟩

/-- Returning to absolute coordinate zero bounds every earlier head column by
the final row coordinate. This is not yet a proof that all exposed side cells
are blank or that a square can be cut out of the staircase. -/
theorem head_column_le_final_row {rows : List (Command Γ Q)} {c d : Config Γ Q}
    (h : Relation.ReflTransGen (Advance rows) c d) (hz : (interpret d).1 = 0) :
    c.left.length ≤ d.row := by
  have hc := (reaches_geometry h).2.1
  dsimp [interpret] at hz
  omega

end PeriodicDomino.Internal.HaltingToTiling.MachineTileRows
