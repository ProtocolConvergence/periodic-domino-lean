module

/-
Computability support for Mathlib's existing denumerable finite-set encoding.
The finite-set code is a list of gaps between sorted element codes. We decode
that list primitively recursively; re-encoding can be justified by total search
for an extensionally equal finite list. No alternative finite-set instance is
introduced, and no efficiency claim is made for that search.
-/
public import Mathlib.Computability.Partrec
public import Mathlib.Logic.Equiv.Finset

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.FiniteComputability

open Primrec

private def raiseStep (p : ℕ × List ℕ) (m : ℕ) : ℕ × List ℕ :=
  (m + p.1 + 1, (m + p.1) :: p.2)

private theorem raiseFold (l : List ℕ) (n : ℕ) (acc : List ℕ) :
    (l.foldl raiseStep (n, acc)).2 = (Denumerable.raise' l n).reverse ++ acc := by
  induction l generalizing n acc with
  | nil => simp [Denumerable.raise']
  | cons m l ih =>
    simp [List.foldl_cons, raiseStep, ih, Denumerable.raise', List.append_assoc]

/-- Decoding the gap list uses a running sum and a reversed accumulator. -/
theorem primrec_raise : Primrec₂ Denumerable.raise' := by
  have hstep : Primrec₂ raiseStep :=
    (pair (nat_add.comp (nat_add.comp snd (fst.comp fst)) (const 1))
      (list_cons.comp (nat_add.comp snd (fst.comp fst)) (snd.comp fst)))
  have hfold : Primrec (fun p : List ℕ × ℕ =>
      (p.1.foldl raiseStep (p.2, [])).2.reverse) :=
    list_reverse.comp (snd.comp (list_foldl fst (pair snd (const []))
      (hstep.comp (fst.comp snd) (snd.comp snd)).to₂))
  exact hfold.of_eq fun p => by simp [raiseFold]

/-- The list furnished by the *existing* denumerable finite-set decoder. -/
def elements {α : Type} [Denumerable α] (s : Finset α) : List α :=
  (Denumerable.raise' (Denumerable.ofNat (List ℕ)
    (@Encodable.encode (Finset α) Denumerable.finset.toEncodable s)) 0).map
      (Denumerable.ofNat α)

theorem primrec_elements {α : Type} [Denumerable α] :
    Primrec (@elements α _) :=
  list_map (primrec_raise.comp ((Primrec.ofNat (List ℕ)).comp Primrec.encode) (const 0))
    ((Primrec.ofNat α).comp snd).to₂

@[simp] theorem elements_toFinset {α : Type} [Denumerable α] [DecidableEq α]
    (s : Finset α) : (elements s).toFinset = s := by
  have h := Denumerable.ofNat_encode s
  change (Finset.map (Denumerable.eqv α).symm.toEmbedding
    (Denumerable.raise'Finset (Denumerable.ofNat (List ℕ)
      (@Encodable.encode (Finset α) Denumerable.finset.toEncodable s)) 0)) = s at h
  refine Eq.trans ?_ h
  ext a
  simp [elements, Denumerable.raise'Finset, Denumerable.eqv]
  constructor
  · rintro ⟨n, hn, heq⟩
    have hn' := congrArg Encodable.encode heq
    simp only [Denumerable.encode_ofNat] at hn'
    exact hn' ▸ hn
  · intro ha
    exact ⟨Encodable.encode a, ha, Denumerable.ofNat_encode a⟩

@[simp] theorem mem_elements {α : Type} [Denumerable α] [DecidableEq α]
    (s : Finset α) (a : α) : a ∈ elements s ↔ a ∈ s := by
  rw [← List.mem_toFinset, elements_toFinset]

/-- Membership and extensional list equality ignore order and duplicates. -/
theorem primrec_list_mem {α : Type} [Primcodable α] :
    PrimrecRel (fun (l : List α) a => a ∈ l) :=
  Primrec.eq.exists_mem_list.of_eq (by simp)

theorem primrec_list_subset {α : Type} [Primcodable α] :
    PrimrecRel (fun (l k : List α) => ∀ a ∈ l, a ∈ k) :=
  PrimrecRel.forall_mem_list (primrec_list_mem.comp snd fst)

/-- Re-encode any finite list by searching the existing finite-set enumeration.
The search terminates because the list's finite set has a code. -/
theorem computable_toFinset {α : Type} [Denumerable α] [DecidableEq α] :
    Computable (@List.toFinset α _) := by
  let test (l : List α) (n : ℕ) : Bool :=
    decide ((∀ a ∈ l, a ∈ elements (Denumerable.ofNat (Finset α) n)) ∧
      (∀ a ∈ elements (Denumerable.ofNat (Finset α) n), a ∈ l))
  have htest : Primrec₂ test :=
    ((primrec_list_subset.comp fst (primrec_elements.comp ((Primrec.ofNat _).comp snd))).and
      (primrec_list_subset.comp (primrec_elements.comp ((Primrec.ofNat _).comp snd)) fst)).decide
  have test_iff (l : List α) (n : ℕ) : test l n = true ↔
      Denumerable.ofNat (Finset α) n = l.toFinset := by
    simp only [test, decide_eq_true_eq]
    conv_rhs => rw [← elements_toFinset (Denumerable.ofNat (Finset α) n)]
    constructor
    · rintro ⟨h₁, h₂⟩
      ext a
      simp only [List.mem_toFinset]
      exact ⟨h₂ a, h₁ a⟩
    · intro h
      constructor <;> intro a ha
      · have : a ∈ l.toFinset := List.mem_toFinset.mpr ha
        rw [← h] at this
        exact List.mem_toFinset.mp this
      · have : a ∈ (elements (Denumerable.ofNat (Finset α) n)).toFinset :=
          List.mem_toFinset.mpr ha
        rw [h] at this
        exact List.mem_toFinset.mp this
  have hr := Partrec.rfind htest.to_comp.partrec₂
  have hm := hr.map ((Computable.ofNat (Finset α)).comp Computable.snd).to₂
  refine hm.of_eq fun l => ?_
  apply Part.ext
  intro s
  constructor
  · intro hs
    obtain ⟨n, hn, rfl⟩ := (Part.mem_map_iff _).mp hs
    have ht : test l n = true := by simpa using Nat.rfind_spec hn
    simpa using (test_iff l n).mp ht
  · intro hs
    have hs' : s = l.toFinset := by simpa using hs
    subst s
    have ht : test l (@Encodable.encode (Finset α) Denumerable.finset.toEncodable l.toFinset) = true :=
      (test_iff _ _).mpr (Denumerable.ofNat_encode _)
    obtain ⟨n, hn, _⟩ := Nat.rfind_min' ht
    have heq := (test_iff l n).mp (by simpa using Nat.rfind_spec hn)
    exact (Part.mem_map_iff _).mpr ⟨n, hn, heq⟩

end PeriodicDomino.Internal.FiniteComputability
