module

/-
Recover a genuine finite port array from a raw accepting Square. The trace and
strip witnesses already in Square are unpacked; no machine semantics is added.
-/
public import PeriodicDomino.Internal.HaltingToTiling.MachineTileArrays

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal.HaltingToTiling.MachineTileArrays

open MachineTiles MachineTileFinitePatches MachineTileSquares MachineTileRows

variable {Γ Q : Type} [Inhabited Γ]

def readCorner (f : Frontier Γ Q) (i : ℕ) : Corner Γ Q := f.corners[i]?.getD (default, none)
def readNorth (f : Frontier Γ Q) (i : ℕ) : Option Q := f.north[i]?.getD none

/-- Retain the actual edge signals joining consecutive finite-palette tiles. -/
theorem paletteStrip_ports {ts : List (Tile Γ Q)}
    {cs ds : List (Corner Γ Q)} {ns ss : List (Option Q)} {w z : Option Q}
    (h : PaletteStrip ts cs ns w ds ss z) :
    ∃ e : ℕ → Option Q, e 0 = w ∧ e cs.length = z ∧ ∀ i, i < cs.length →
      (cs[i]?.getD (default, none), ns[i]?.getD none, e i,
        ds[i]?.getD (default, none), e (i+1), ss[i]?.getD none) ∈ ts := by
  induction h with
  | nil w => exact ⟨fun _ => w, rfl, rfl, by intro i hi; simp at hi⟩
  | @cons c d n w e s z cs ds ns ss ht hr ih =>
    obtain ⟨f, hf0, hfl, hm⟩ := ih
    refine ⟨fun i => Nat.casesOn i w f, rfl, hfl, ?_⟩
    intro i hi
    cases i with
    | zero =>
      change (c, n, w, d, f 0, s) ∈ ts
      rw [hf0]; exact ht
    | succ i => exact hm i (by simpa using hi)

/-- Unroll the finite row trace; the row coordinate counts its steps exactly. -/
theorem reaches_path {ts : List (Tile Γ Q)} {a b : Frontier Γ Q}
    (h : Relation.ReflTransGen (Row ts) a b) :
    ∃ (n : ℕ) (f : ℕ → Frontier Γ Q), f 0 = a ∧ f n = b ∧
      (∀ i, i < n → Row ts (f i) (f (i+1))) ∧ b.row = a.row + n := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, by intro i hi; omega, by omega⟩
  | @tail b c hr hs ih =>
    obtain ⟨n, f, h0, hn, hstep, hlen⟩ := ih
    refine ⟨n+1, fun i => if i ≤ n then f i else c, ?_, ?_, ?_, ?_⟩
    · simpa using h0
    · simp
    · intro i hi
      by_cases hin : i < n
      · simpa only [if_pos (show i ≤ n by omega), if_pos (show i+1 ≤ n by omega)] using hstep i hin
      · have he : i = n := by omega
        subst i
        simpa only [if_pos (le_refl n), if_neg (show ¬ n+1 ≤ n by omega), hn] using hs
    · have hh := (row_geometry hs).1
      omega

theorem row_ports {ts : List (Tile Γ Q)} {f g : Frontier Γ Q} {k : ℕ}
    (h : Row ts f g) (hk : f.north.length = k) :
    ∃ e : ℕ → Option Q, e 0 = none ∧ e k = none ∧
      (∀ i, i < k → (readCorner f i, readNorth f i, e i,
        readCorner g (i+1), e (i+1), readNorth g i) ∈ ts) ∧
      readCorner g 0 = (default, none) ∧ readCorner f k = (default, none) := by
  obtain ⟨input, out, ss, hi, hs, ho, hn, _⟩ := h
  have hlen : input.length = k := ((paletteStrip_lengths hs).1.symm).trans hk
  obtain ⟨e, he0, hek, hm⟩ := paletteStrip_ports hs
  refine ⟨e, he0, hlen ▸ hek, ?_, ?_, ?_⟩
  · intro i hil
    simpa only [readCorner, readNorth, hi, ho, hn,
      List.getElem?_append_left (show i < input.length by omega), List.getElem?_cons_succ] using
      hm i (by omega)
  · simp [readCorner, ho]
  · simp [readCorner, hi, hlen]

/-- Converse of Grid.square, obtained from the original finite row and tile witnesses. -/
theorem grid_of_square {ts : List (Tile Γ Q)} {initial final : Q} {k : ℕ}
    (h : Square ts initial final k) : Nonempty (Grid ts initial final k) := by
  obtain ⟨n, f, h0, hn, hstep, hlen⟩ := reaches_path h.2
  have hnk : n = k := by simpa only [top, bottom, Nat.zero_add] using hlen.symm
  subst n
  have hwidth : ∀ i, i ≤ k → (f i).north.length = k := by
    intro i hi
    induction i with
    | zero => simp [h0, top]
    | succ i ih => exact (row_geometry (hstep i (by omega))).2.2.1.trans (ih (by omega))
  have hp : ∀ y : Fin k, ∃ e : ℕ → Option Q, e 0 = none ∧ e k = none ∧
      (∀ i, i < k → (readCorner (f y.val) i, readNorth (f y.val) i, e i,
        readCorner (f (y.val+1)) (i+1), e (i+1), readNorth (f (y.val+1)) i) ∈ ts) ∧
      readCorner (f (y.val+1)) 0 = (default, none) ∧
      readCorner (f y.val) k = (default, none) :=
    fun y => row_ports (hstep y.val y.isLt) (hwidth y.val (by omega))
  choose e he0 hek hm hwest heast using hp
  refine ⟨{
    corner := fun x y => readCorner (f y.val) x.val
    north := fun x y => readNorth (f y.val) x.val
    east := fun x y => e y x.val
    member := fun x y => hm y x.val x.isLt
    west_empty := he0
    east_empty := hek
    west_blank := hwest
    east_blank := heast
    top_corner := ?_
    bottom_corner := ?_
    top_empty := ?_
    bottom_empty := ?_ }⟩
  · intro x
    cases x using Fin.cases with
    | zero => simp [readCorner, h0, top]
    | succ x => simp [readCorner, h0, top, x.isLt]
  · intro x
    by_cases hx : x.val = k
    · simp [readCorner, hn, bottom, hx]
    · have hi : x.val < k := by omega
      simp only [readCorner, Fin.val_last, hn, bottom, if_neg hx]
      rw [List.getElem?_append_left (by simpa using hi)]
      simp [hi]
  · intro x
    simp [readNorth, h0, top, x.isLt]
  · intro x
    simp [readNorth, hn, bottom, x.isLt]

end PeriodicDomino.Internal.HaltingToTiling.MachineTileArrays
