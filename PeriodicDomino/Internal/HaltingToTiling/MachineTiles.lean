module

/-
The six machine-tile families of Mazoyer–Rapaport RR-1997-34, Figure 12:
alphabet, north/west merging, right, left, and stay. Symbols (with an optional
head state) travel from NW to SE corners. Head-state signals travel on edges.
Corner transport is diagonal, not an ordinary four-edge Wang alphabet.

The finite-strip semantics below accounts for merging tiles explicitly. In
particular a left move sends a south signal which is merged on the next row.
-/
public import PeriodicDomino.Internal.HaltingToTiling.NormalizedTables

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.MachineTiles

variable {Γ Q : Type}

abbrev Corner (Γ Q : Type) := Γ × Option Q
abbrev Command (Γ Q : Type) := Q × Γ × (Q × Γ × Option Bool)

def Functional (rows : List (Command Γ Q)) : Prop :=
  ∀ {q a v w}, (q, a, v) ∈ rows → (q, a, w) ∈ rows → v = w

/-- Arguments: NW corner, north/west inputs, SE corner, east/south outputs.
Unlabelled edges in Figure 12 carry `none`, not arbitrary unconstrained signals. -/
inductive Rule (rows : List (Command Γ Q)) :
    Corner Γ Q → Option Q → Option Q → Corner Γ Q → Option Q → Option Q → Prop
  | copy (a : Γ) : Rule rows (a, none) none none (a, none) none none
  | mergeNorth (a : Γ) (q : Q) : Rule rows (a, none) (some q) none (a, some q) none none
  | mergeWest (a : Γ) (q : Q) : Rule rows (a, none) none (some q) (a, some q) none none
  | right {q q' : Q} {a b : Γ} (h : (q, a, (q', b, some true)) ∈ rows) :
      Rule rows (a, some q) none none (b, none) (some q') none
  | left {q q' : Q} {a b : Γ} (h : (q, a, (q', b, some false)) ∈ rows) :
      Rule rows (a, some q) none none (b, none) none (some q')
  | stay {q q' : Q} {a b : Γ} (h : (q, a, (q', b, none)) ∈ rows) :
      Rule rows (a, some q) none none (b, some q') none none

/-- Determinism uses all three incoming pieces: the diagonal corner and the
north/west edge signals. It is not yet the four-edge Wang contract. -/
theorem rule_deterministic {rows : List (Command Γ Q)} (hf : Functional rows)
    {c d d' : Corner Γ Q} {n w e s e' s' : Option Q}
    (h : Rule rows c n w d e s) (h' : Rule rows c n w d' e' s') :
    d = d' ∧ e = e' ∧ s = s' := by
  cases h with
  | copy => cases h'; exact ⟨rfl, rfl, rfl⟩
  | mergeNorth => cases h'; exact ⟨rfl, rfl, rfl⟩
  | mergeWest => cases h'; exact ⟨rfl, rfl, rfl⟩
  | right hr =>
    cases h' with
    | right hr' => cases hf hr hr'; exact ⟨rfl, rfl, rfl⟩
    | left hl => cases hf hr hl
    | stay hs => cases hf hr hs
  | left hl =>
    cases h' with
    | right hr => cases hf hl hr
    | left hl' => cases hf hl hl'; exact ⟨rfl, rfl, rfl⟩
    | stay hs => cases hf hl hs
  | stay hs =>
    cases h' with
    | right hr => cases hf hs hr
    | left hl => cases hf hs hl
    | stay hs' => cases hf hs hs'; exact ⟨rfl, rfl, rfl⟩

/-- No local tile creates, destroys, splits, or combines head-state tokens. -/
theorem token_conservation {rows : List (Command Γ Q)}
    {c d : Corner Γ Q} {n w e s : Option Q} (h : Rule rows c n w d e s) :
    c.2.isSome.toNat + n.isSome.toNat + w.isSome.toNat =
      d.2.isSome.toNat + e.isSome.toNat + s.isSome.toNat := by
  cases h <;> rfl

theorem at_most_one_input {rows : List (Command Γ Q)}
    {c d : Corner Γ Q} {n w e s : Option Q} (h : Rule rows c n w d e s) :
    c.2.isSome.toNat + n.isSome.toNat + w.isSome.toNat ≤ 1 := by
  cases h <;> simp

/-- A horizontal finite strip. Each tile's east signal is the next tile's west
signal. The two corner lists are the NW/SE values, not vertically aligned
successive tape configurations: the next row's NW values shift by one column. -/
inductive Strip (rows : List (Command Γ Q)) :
    List (Corner Γ Q) → List (Option Q) → Option Q →
    List (Corner Γ Q) → List (Option Q) → Option Q → Prop
  | nil (w : Option Q) : Strip rows [] [] w [] [] w
  | cons {c d : Corner Γ Q} {n w e s z : Option Q}
      {cs ds : List (Corner Γ Q)} {ns ss : List (Option Q)}
      (tile : Rule rows c n w d e s) (rest : Strip rows cs ns e ds ss z) :
      Strip rows (c :: cs) (n :: ns) w (d :: ds) (s :: ss) z

theorem strip_deterministic {rows : List (Command Γ Q)} (hf : Functional rows)
    {cs ds ds' : List (Corner Γ Q)} {ns ss ss' : List (Option Q)} {w z z' : Option Q}
    (h : Strip rows cs ns w ds ss z) (h' : Strip rows cs ns w ds' ss' z') :
    ds = ds' ∧ ss = ss' ∧ z = z' := by
  induction h generalizing ds' ss' z' with
  | nil => cases h'; exact ⟨rfl, rfl, rfl⟩
  | cons ht hr ih =>
    cases h' with
    | cons ht' hr' =>
      obtain ⟨rfl, rfl, rfl⟩ := rule_deterministic hf ht ht'
      obtain ⟨rfl, rfl, rfl⟩ := ih hr'
      exact ⟨rfl, rfl, rfl⟩

theorem strip_append {rows : List (Command Γ Q)}
    {cs ds cs' ds' : List (Corner Γ Q)} {ns ss ns' ss' : List (Option Q)}
    {w mid z : Option Q}
    (h : Strip rows cs ns w ds ss mid) (h' : Strip rows cs' ns' mid ds' ss' z) :
    Strip rows (cs ++ cs') (ns ++ ns') w (ds ++ ds') (ss ++ ss') z := by
  induction h with
  | nil => exact h'
  | cons ht _ ih => exact Strip.cons ht (ih h')

def plain (word : List Γ) : List (Corner Γ Q) := word.map fun a => (a, none)
def quiet (word : List Γ) : List (Option Q) := List.replicate word.length none

theorem copy_strip (rows : List (Command Γ Q)) (word : List Γ) :
    Strip rows (plain word) (quiet word) none (plain word) (quiet word) none := by
  induction word with
  | nil => exact .nil none
  | cons a word ih => exact .cons (.copy a) ih

/-- The actual two-tile right-move patch: transition then west merging. -/
theorem right_patch {rows : List (Command Γ Q)} {q q' : Q} {a b : Γ}
    (h : (q, a, (q', b, some true)) ∈ rows) (r : Γ) :
    Strip rows [(a, some q), (r, none)] [none, none] none
      [(b, none), (r, some q')] [none, none] none :=
  .cons (.right h) (.cons (.mergeWest r q') (.nil none))

theorem stay_patch {rows : List (Command Γ Q)} {q q' : Q} {a b : Γ}
    (h : (q, a, (q', b, none)) ∈ rows) :
    Strip rows [(a, some q)] [none] none [(b, some q')] [none] none :=
  .cons (.stay h) (.nil none)

/-- A left move does not place a headed corner in this row. It emits the
south signal consumed by `merge_north_strip` on the next row. -/
theorem left_patch {rows : List (Command Γ Q)} {q q' : Q} {a b : Γ}
    (h : (q, a, (q', b, some false)) ∈ rows) :
    Strip rows [(a, some q)] [none] none [(b, none)] [some q'] none :=
  .cons (.left h) (.nil none)

theorem right_strip {rows : List (Command Γ Q)} {q q' : Q} {a b : Γ}
    (h : (q, a, (q', b, some true)) ∈ rows) (left right : List Γ) (r : Γ) :
    Strip rows (plain left ++ [(a, some q), (r, none)] ++ plain right)
      (quiet left ++ [none, none] ++ quiet right) none
      (plain left ++ [(b, none), (r, some q')] ++ plain right)
      (quiet left ++ [none, none] ++ quiet right) none :=
  strip_append (strip_append (copy_strip rows left) (right_patch h r)) (copy_strip rows right)

theorem stay_strip {rows : List (Command Γ Q)} {q q' : Q} {a b : Γ}
    (h : (q, a, (q', b, none)) ∈ rows) (left right : List Γ) :
    Strip rows (plain left ++ [(a, some q)] ++ plain right)
      (quiet left ++ [none] ++ quiet right) none
      (plain left ++ [(b, some q')] ++ plain right)
      (quiet left ++ [none] ++ quiet right) none :=
  strip_append (strip_append (copy_strip rows left) (stay_patch h)) (copy_strip rows right)

theorem left_strip {rows : List (Command Γ Q)} {q q' : Q} {a b : Γ}
    (h : (q, a, (q', b, some false)) ∈ rows) (left right : List Γ) :
    Strip rows (plain left ++ [(a, some q)] ++ plain right)
      (quiet left ++ [none] ++ quiet right) none
      (plain left ++ [(b, none)] ++ plain right)
      (quiet left ++ [some q'] ++ quiet right) none :=
  strip_append (strip_append (copy_strip rows left) (left_patch h)) (copy_strip rows right)

/-- The delayed north-merging row copies all other cells unchanged. -/
theorem merge_north_strip (rows : List (Command Γ Q)) (q : Q) (a : Γ) (left right : List Γ) :
    Strip rows (plain left ++ [(a, none)] ++ plain right)
      (quiet left ++ [some q] ++ quiet right) none
      (plain left ++ [(a, some q)] ++ plain right)
      (quiet left ++ [none] ++ quiet right) none :=
  strip_append (strip_append (copy_strip rows left)
    (.cons (.mergeNorth a q) (.nil none))) (copy_strip rows right)

/-- A headed input cannot be consumed by an alphabet or merging tile. -/
theorem corner_strip_command {rows : List (Command Γ Q)} {q : Q} {a : Γ}
    (left right : List Γ) {out : List (Corner Γ Q)} {south : List (Option Q)}
    (h : Strip rows (plain left ++ [(a, some q)] ++ plain right)
      (quiet left ++ [none] ++ quiet right) none out south none) :
    ∃ v, (q, a, v) ∈ rows := by
  induction left generalizing out south with
  | nil =>
    cases h with
    | cons ht hr =>
      cases ht with
      | right hm => exact ⟨_, hm⟩
      | left hm => exact ⟨_, hm⟩
      | stay hm => exact ⟨_, hm⟩
  | cons x left ih =>
    cases h with
    | cons ht hr =>
      cases ht
      exact ih hr

/-- A right-moving head cannot escape the strip's eastern boundary. -/
theorem no_right_escape {rows : List (Command Γ Q)} (hf : Functional rows)
    {q q' : Q} {a b : Γ} (hm : (q, a, (q', b, some true)) ∈ rows)
    (left : List Γ) {out : List (Corner Γ Q)} {south : List (Option Q)} :
    ¬ Strip rows (plain left ++ [(a, some q)] ++ plain [])
      (quiet left ++ [none] ++ quiet ([] : List Γ)) none out south none := by
  intro h
  induction left generalizing out south with
  | nil =>
    cases h with
    | cons ht hr =>
      obtain ⟨_, rfl, _⟩ := rule_deterministic hf ht (.right hm)
      cases hr
  | cons x left ih =>
    cases h with
    | cons ht hr =>
      cases ht
      exact ih hr

theorem normalized_functional {Γ' Q' : Type} [Inhabited Γ'] [Inhabited Q'] [Fintype Γ']
    (M : Turing.TM0.Machine Γ' Q') (start : Q') (qs : List Q') :
    Functional (NormalizationComputability.table M start qs) := by
  intro q a v w hv hw
  exact NormalizedTables.table_deterministic M start qs q a v w hv hw

end PeriodicDomino.Internal.HaltingToTiling.MachineTiles
