module

/-
Primitive-recursive operations on the existing H alphabet. Fixed finite
scaffold functions are finite lookup tables; machine types retain their given
Primcodable encodings. The public scalar tile code is unchanged.
-/
public import PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace PeriodicDomino.Internal.HaltingToTiling.BoardBorderTiles

/-- A fixed coding of this one finite type, independent of the source program.
It does not replace the explicit code used by BoardScaffold.encodeTile. -/
noncomputable scoped instance : Primcodable Tile :=
  Primcodable.ofEquiv (Fin (Fintype.card Tile)) (Fintype.equivFin Tile)

end PeriodicDomino.Internal.HaltingToTiling.BoardBorderTiles

namespace PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles

open scoped BoardBorderTiles
open Primrec
variable {Γ Q : Type}

def Data.codeEquiv : Data Γ Q ≃
    Option (MachineTiles.Corner Γ Q) × Option Q × Option Q ×
      Option (MachineTiles.Corner Γ Q) × Option Q × Option Q where
  toFun d := (d.nw, d.n, d.w, d.se, d.e, d.s)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

scoped instance [Primcodable Γ] [Primcodable Q] : Primcodable (Data Γ Q) :=
  Primcodable.ofEquiv _ Data.codeEquiv

variable [Primcodable Γ] [Primcodable Q]

theorem Data.primrec_code : Primrec (Data.codeEquiv (Γ := Γ) (Q := Q)) := Primrec.of_equiv

theorem Data.primrec_nw : Primrec (Data.nw : Data Γ Q → _) := fst.comp Data.primrec_code
theorem Data.primrec_n : Primrec (Data.n : Data Γ Q → _) := (fst.comp snd).comp Data.primrec_code
theorem Data.primrec_w : Primrec (Data.w : Data Γ Q → _) := (fst.comp (snd.comp snd)).comp Data.primrec_code
theorem Data.primrec_se : Primrec (Data.se : Data Γ Q → _) :=
  (fst.comp (snd.comp (snd.comp snd))).comp Data.primrec_code
theorem Data.primrec_e : Primrec (Data.e : Data Γ Q → _) :=
  (fst.comp (snd.comp (snd.comp (snd.comp snd)))).comp Data.primrec_code
theorem Data.primrec_s : Primrec (Data.s : Data Γ Q → _) :=
  (snd.comp (snd.comp (snd.comp (snd.comp snd)))).comp Data.primrec_code

theorem primrec_lift : Primrec (lift : MachineTileAlphabet.Tile Γ Q → Data Γ Q) := by
  apply (Primrec.of_equiv_iff Data.codeEquiv).mp
  exact (option_some.comp fst).pair ((fst.comp snd).pair ((fst.comp (snd.comp snd)).pair
    ((option_some.comp (fst.comp (snd.comp (snd.comp snd)))).pair
      ((fst.comp (snd.comp (snd.comp (snd.comp snd)))).pair
        (snd.comp (snd.comp (snd.comp (snd.comp snd))))))))

theorem primrec_data (blank : Γ) (initial final : Q) : Primrec (data blank initial final) := by
  exact (option_casesOn snd ((dom_finite (border blank initial final)).comp (snd.comp fst))
    (primrec_lift.comp snd).to₂).of_eq (fun t => by cases h : t.2 <;> simp [data, h])

theorem primrec_encodeTile : Primrec (encodeTile : Tile Γ Q → ℕ) :=
  Primrec₂.natPair.comp ((dom_finite BoardScaffold.encodeTile).comp fst) (Primrec.encode.comp snd)

theorem primrec_encodeBlock : Primrec (encodeBlock : Tile Γ Q × Tile Γ Q × Tile Γ Q × Tile Γ Q → _) :=
  (primrec_encodeTile.comp fst).pair ((primrec_encodeTile.comp (fst.comp snd)).pair
    ((primrec_encodeTile.comp (fst.comp (snd.comp snd))).pair
      (primrec_encodeTile.comp (snd.comp (snd.comp snd)))))

/-- The full original matching predicate, including the finite scaffold test,
absent versus present corners, both edge signals, and machine corner equality. -/
theorem primrec_matches (blank : Γ) (initial final : Q) :
    PrimrecPred (fun p : Tile Γ Q × Tile Γ Q × Tile Γ Q × Tile Γ Q =>
      Matches blank initial final p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hab : Primrec (fun p : Tile Γ Q × Tile Γ Q × Tile Γ Q × Tile Γ Q =>
      (p.1.1, p.2.1.1, p.2.2.1.1, p.2.2.2.1)) :=
    (fst.comp fst).pair ((fst.comp (fst.comp snd)).pair
      ((fst.comp (fst.comp (snd.comp snd))).pair (fst.comp (snd.comp (snd.comp snd)))))
  have hs : PrimrecPred (fun p : BoardScaffold.Tile × BoardScaffold.Tile × BoardScaffold.Tile × BoardScaffold.Tile =>
      BoardScaffold.Matches p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    (dom_finite (fun p : BoardScaffold.Tile × BoardScaffold.Tile × BoardScaffold.Tile × BoardScaffold.Tile =>
      decide (BoardScaffold.Matches p.1 p.2.1 p.2.2.1 p.2.2.2))).primrecPred
  have ha := (primrec_data blank initial final).comp
    (show Primrec (fun p : Tile Γ Q × Tile Γ Q × Tile Γ Q × Tile Γ Q => p.1) from fst)
  have hb := (primrec_data blank initial final).comp
    (show Primrec (fun p : Tile Γ Q × Tile Γ Q × Tile Γ Q × Tile Γ Q => p.2.1) from fst.comp snd)
  have hc := (primrec_data blank initial final).comp
    (show Primrec (fun p : Tile Γ Q × Tile Γ Q × Tile Γ Q × Tile Γ Q => p.2.2.1) from
      fst.comp (snd.comp snd))
  have hd := (primrec_data blank initial final).comp
    (show Primrec (fun p : Tile Γ Q × Tile Γ Q × Tile Γ Q × Tile Γ Q => p.2.2.2) from
      snd.comp (snd.comp snd))
  exact (hs.comp hab).and
    ((Primrec.eq.comp (Data.primrec_nw.comp hd) (Data.primrec_se.comp ha)).and
      ((Primrec.eq.comp (Data.primrec_n.comp hd) (Data.primrec_s.comp hb)).and
        (Primrec.eq.comp (Data.primrec_w.comp hd) (Data.primrec_e.comp hc))))

end PeriodicDomino.Internal.HaltingToTiling.MachineBoardTiles
