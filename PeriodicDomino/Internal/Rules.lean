module

/- PeriodicDomino.Internal — core types -/

public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal

abbrev Genome := ℕ
def dead : Genome := 0
def alive (g : Genome) : Prop := g ≠ 0

abbrev Xi := Finset (Genome × Genome × Genome)

def children (ξ : Xi) (a b : Genome) : Finset Genome :=
  (ξ.filter fun (x, y, _) => (x = a ∧ y = b) ∨ (x = b ∧ y = a)).image
    fun (_, _, c) => c

/-- Compatibility as a Prop. -/
def compatible (ξ : Xi) (a b : Genome) : Prop := (children ξ a b).Nonempty

/-- Compatibility as a decidable Bool (for Finset.filter). -/
def compatibleDec (ξ : Xi) (a b : Genome) : Bool :=
  (children ξ a b).Nonempty

/-- A deterministic spawning relation gives every parent pair at most one
possible child. CircLife permits general finite relations, but the
NW-deterministic reduction targets this stronger subclass. -/
def Xi.Deterministic (ξ : Xi) : Prop :=
  ∀ left right child₁ child₂,
    child₁ ∈ children ξ left right →
    child₂ ∈ children ξ left right →
    child₁ = child₂

/-- A concrete possible child witnesses compatibility of its parents. -/
theorem compatible_of_mem_children (ξ : Xi) (a b c : Genome)
    (hc : c ∈ children ξ a b) : compatible ξ a b :=
  ⟨c, hc⟩

structure Problem where
  genomes : Finset Genome
  xi : Xi

instance : Primcodable Problem :=
  Primcodable.ofEquiv (Finset Genome × Xi)
    { toFun := λ p => (p.genomes, p.xi)
      invFun := λ ⟨g, x⟩ => { genomes := g, xi := x }
      left_inv := by intro p; simp
      right_inv := by intro ⟨g, x⟩; simp }

def Problem.wellFormed (p : Problem) : Prop :=
  ∀ (a b c : Genome), (a, b, c) ∈ p.xi → a ∈ p.genomes ∧ b ∈ p.genomes ∧ c ∈ p.genomes

def Problem.commutative (p : Problem) : Prop :=
  ∀ (a b c : Genome), (a, b, c) ∈ p.xi → (b, a, c) ∈ p.xi

/-- The problem belongs to the deterministic CircLife subclass. -/
def Problem.deterministic (p : Problem) : Prop := Xi.Deterministic p.xi

def Problem.noParentSpawn (p : Problem) : Prop :=
  ∀ (a b c : Genome), c ∈ children p.xi a b →
    ¬ compatible p.xi a c ∧ ¬ compatible p.xi c b

/-- `child` was spawned by `parent` and `other`, while `parent` was
spawned by `grandparent` and `coGrandparent`.

This argument order follows the prose and SMT model while `Xi` itself stores
triples as `(leftParent, rightParent, child)`. -/
def SpawnedBy (ξ : Xi) (child leftParent rightParent : Genome) : Prop :=
  child ∈ children ξ leftParent rightParent

/-- Children are incompatible with their grandparents.

If `parent` is a child of `grandparent` and `coGrandparent`, and `child` is in
turn a child of `parent` and `other`, then `grandparent` and `child` cannot
spawn. Symmetry of `children` supplies the corresponding fact for either side
of either parent pair. -/
def Problem.noGrandparentSpawn (p : Problem) : Prop :=
  ∀ (grandparent coGrandparent parent other child : Genome),
    SpawnedBy p.xi parent grandparent coGrandparent →
    SpawnedBy p.xi child parent other →
    ¬ compatible p.xi grandparent child

/-- Parent order is physically irrelevant. -/
theorem children_comm (ξ : Xi) (a b : Genome) : children ξ a b = children ξ b a := by
  unfold children
  congr 1
  ext x
  aesop

/-- Compatibility is symmetric even when `Xi` stores only one orientation. -/
theorem compatible_comm (ξ : Xi) (a b : Genome) :
    compatible ξ a b ↔ compatible ξ b a := by
  rw [compatible, compatible, children_comm ξ a b]

/-- The grandparent restriction applies from either side of a parent's own
parent pair. -/
theorem Problem.noGrandparentSpawn_from_right (p : Problem)
    (h : p.noGrandparentSpawn)
    (grandparent coGrandparent parent other child : Genome)
    (hparent : SpawnedBy p.xi parent coGrandparent grandparent)
    (hchild : SpawnedBy p.xi child parent other) :
    ¬ compatible p.xi grandparent child := by
  apply h grandparent coGrandparent parent other child
  · simpa [SpawnedBy, children_comm p.xi grandparent coGrandparent] using hparent
  · exact hchild

/-- The grandparent restriction also applies when the parent participates on
the right side of the child's spawning pair. -/
theorem Problem.noGrandparentSpawn_through_rightParent (p : Problem)
    (h : p.noGrandparentSpawn)
    (grandparent coGrandparent parent other child : Genome)
    (hparent : SpawnedBy p.xi parent grandparent coGrandparent)
    (hchild : SpawnedBy p.xi child other parent) :
    ¬ compatible p.xi child grandparent := by
  rw [compatible_comm p.xi child grandparent]
  apply h grandparent coGrandparent parent other child
  · exact hparent
  · simpa [SpawnedBy, children_comm p.xi parent other] using hchild

end PeriodicDomino.Internal
