module

/-
Convert finite 2×2 neighborhood constraints to ordinary four-edge Wang tiles.
The NW, NE, and SW entries determine the SE entry. Overlapping edge pairs
then give exactly our north/west edge-color determinism. Both translations
preserve the same period vector, including non-axis-aligned periods.

This is a representation adapter, not a transcription or proof of the paper's
machine rules or aperiodic scaffold.
-/
public import PeriodicDomino.Internal.Computability
public import Mathlib.Computability.Reduce

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.NeighborhoodEncoding

open PeriodicDomino.Wang

/-- Entries are NW, NE, SW, SE, in that order. -/
abbrev Square := ℕ × ℕ × ℕ × ℕ

/-- The three predecessor entries uniquely determine an allowed square. -/
def NwUnique (blocks : Finset Square) : Prop :=
  ∀ a ∈ blocks, ∀ b ∈ blocks,
    a.1 = b.1 → a.2.1 = b.2.1 → a.2.2.1 = b.2.2.1 → a = b

/-- A shared edge carries the two entries along that edge. -/
def encode (a : Square) : Tile where
  W := Nat.pair a.1 a.2.2.1
  N := Nat.pair a.1 a.2.1
  S := Nat.pair a.2.2.1 a.2.2.2
  E := Nat.pair a.2.1 a.2.2.2

def decode (t : Tile) : Square :=
  ((Nat.unpair t.N).1, (Nat.unpair t.N).2,
    (Nat.unpair t.S).1, (Nat.unpair t.S).2)

@[simp] theorem decode_encode (a : Square) : decode (encode a) = a := by
  rcases a with ⟨a, b, c, d⟩
  simp [decode, encode]

def tiles (blocks : Finset Square) : Finset Tile := blocks.image encode

private theorem encode_decode {blocks : Finset Square} {t : Tile}
    (ht : t ∈ tiles blocks) : encode (decode t) = t := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht
  rw [decode_encode]

/-- The proof-carrying target uses the original edge-color NW contract. -/
def compile (blocks : Finset Square) (h : NwUnique blocks) : NwDeterministicTileSet where
  tiles := tiles blocks
  nw_deterministic := by
    intro n w
    apply Finset.card_le_one.mpr
    intro t ht u hu
    obtain ⟨ht, htN, htW⟩ := Finset.mem_filter.mp ht
    obtain ⟨hu, huN, huW⟩ := Finset.mem_filter.mp hu
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
    have hn := congrArg Nat.unpair (htN.trans huN.symm)
    have hw := congrArg Nat.unpair (htW.trans huW.symm)
    simp only [encode, Nat.unpair_pair] at hn hw
    exact congrArg encode (h a ha b hb
      (congrArg (fun p : ℕ × ℕ => p.1) hn)
      (congrArg (fun p : ℕ × ℕ => p.2) hn)
      (congrArg (fun p : ℕ × ℕ => p.2) hw))

/-- Read the overlapping 2×2 neighborhood of a scalar plane configuration. -/
def square (s : ℤ → ℤ → ℕ) (x y : ℤ) : Square :=
  (s x y, s (x+1) y, s x (y+1), s (x+1) (y+1))

/-- The same one-nonzero-vector periodicity convention as `PeriodicDomino.Wang.PDP`. -/
def PeriodicModel (blocks : Finset Square) : Prop :=
  ∃ s : ℤ → ℤ → ℕ,
    (∀ x y, square s x y ∈ blocks) ∧
    ∃ dx dy : ℤ, (dx ≠ 0 ∨ dy ≠ 0) ∧ ∀ x y, s (x+dx) (y+dy) = s x y

theorem periodicModel_to_pdp (blocks : Finset Square) (h : NwUnique blocks)
    (hs : PeriodicModel blocks) : PDP (compile blocks h) := by
  obtain ⟨s, hs, dx, dy, hv, hp⟩ := hs
  refine ⟨fun x y => encode (square s x y), ?_, ?_, ?_, dx, dy, hv, ?_⟩
  · intro x y; rfl
  · intro x y; rfl
  · intro x y; exact Finset.mem_image.mpr ⟨_, hs x y, rfl⟩
  · intro x y
    apply congrArg encode
    simp only [square, show x + dx + 1 = x + 1 + dx by omega,
      show y + dy + 1 = y + 1 + dy by omega, hp]

theorem pdp_to_periodicModel (blocks : Finset Square) (h : NwUnique blocks)
    (hf : PDP (compile blocks h)) : PeriodicModel blocks := by
  obtain ⟨f, he, hs, hm, dx, dy, hv, hp⟩ := hf
  let q : ℤ → ℤ → Square := fun x y => decode (f x y)
  have hq (x y : ℤ) : q x y ∈ blocks := by
    obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp (hm x y)
    simpa [q, ← heq] using ha
  have henc (x y : ℤ) : encode (q x y) = f x y := encode_decode (hm x y)
  have hedge (x y : ℤ) :
      (q x y).2.1 = (q (x+1) y).1 ∧
      (q x y).2.2.2 = (q (x+1) y).2.2.1 := by
    have hh : (encode (q x y)).E = (encode (q (x+1) y)).W := by
      rw [henc, henc]; exact he x y
    have hh' := congrArg Nat.unpair hh
    simpa only [encode, Nat.unpair_pair, Prod.mk.injEq] using hh'
  have vedge (x y : ℤ) :
      (q x y).2.2.1 = (q x (y+1)).1 ∧
      (q x y).2.2.2 = (q x (y+1)).2.1 := by
    have hh : (encode (q x y)).S = (encode (q x (y+1))).N := by
      rw [henc, henc]; exact hs x y
    have hh' := congrArg Nat.unpair hh
    simpa only [encode, Nat.unpair_pair, Prod.mk.injEq] using hh'
  refine ⟨fun x y => (q x y).1, ?_, dx, dy, hv, ?_⟩
  · intro x y
    have hsq : square (fun x y => (q x y).1) x y = q x y := by
      apply Prod.ext
      · rfl
      apply Prod.ext
      · exact (hedge x y).1.symm
      apply Prod.ext
      · exact (vedge x y).1.symm
      exact ((hedge x y).2.trans (vedge (x+1) y).1).symm
    rw [hsq]
    exact hq x y
  · intro x y
    exact congrArg (fun t => (decode t).1) (hp x y)

/-- Neither direction adds a second period or changes the given vector. -/
theorem periodicModel_iff_pdp (blocks : Finset Square) (h : NwUnique blocks) :
    PeriodicModel blocks ↔ PDP (compile blocks h) :=
  ⟨periodicModel_to_pdp blocks h, pdp_to_periodicModel blocks h⟩

theorem primrec_encode : Primrec encode := by
  apply Primrec.encode_iff.mp
  change Primrec (fun a : Square => Encodable.encode
    (Nat.pair a.1 a.2.2.1, Nat.pair a.1 a.2.1,
      Nat.pair a.2.2.1 a.2.2.2, Nat.pair a.2.1 a.2.2.2))
  open Primrec in
  exact Primrec.encode.comp
    ((Primrec₂.natPair.comp fst (fst.comp (snd.comp snd))).pair
      ((Primrec₂.natPair.comp fst (fst.comp snd)).pair
        ((Primrec₂.natPair.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))).pair
          (Primrec₂.natPair.comp (fst.comp snd) (snd.comp (snd.comp snd))))))

/-- Reuse the existing finite-set encodings, without introducing a new one. -/
theorem computable_tiles : Computable tiles := by
  open Primrec FiniteComputability in
  exact (computable_toFinset.comp
    (list_map primrec_elements (primrec_encode.comp snd).to₂).to_comp).of_eq
    (fun blocks => by
      ext t
      simp [tiles, FiniteComputability.mem_elements])

/-- Any computable family of deterministic neighborhood systems compiles
computably into the exact proof-carrying Wang source type. -/
theorem computable_compile {α : Type} [Primcodable α]
    (f : α → Finset Square) (hf : Computable f) (h : ∀ a, NwUnique (f a)) :
    Computable (fun a => compile (f a) (h a)) :=
  computable_nwTileSet_iff.mpr (computable_tiles.comp hf)

/-- A reusable source-family reduction; the family still has to be constructed
and its machine/board correctness proved. -/
theorem family_manyOneReducible_pdp {α : Type} [Primcodable α]
    (f : α → Finset Square) (hf : Computable f) (h : ∀ a, NwUnique (f a)) :
    (fun a => PeriodicModel (f a)) ≤₀ PDP :=
  ⟨fun a => compile (f a) (h a), computable_compile f hf h,
    fun a => periodicModel_iff_pdp (f a) (h a)⟩

end PeriodicDomino.Internal.HaltingToTiling.NeighborhoodEncoding
