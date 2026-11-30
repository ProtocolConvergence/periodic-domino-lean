module

public import PeriodicDomino.Basic
public import PeriodicDomino.Internal.PeriodicGridPlane

public section

namespace PeriodicDomino.Wang
open PeriodicDomino.Internal

/-- Two distinct rows with matching south-edge traces along translated rays suffice for a
torus tiling. Both rays run east; neither trace need be periodic. -/
theorem hasPeriodicTiling_of_matching_row_rays {s : Finset Tile} {f : ℤ → ℤ → Tile}
    (hf : IsTiling s f) (upper lower a b : ℤ) (rows : upper < lower)
    (seam : ∀ n : ℤ, 0 ≤ n →
      (f upper (a + n)).S = (f lower (b + n)).S) : HasPeriodicTiling s := by
  let h := (lower - upper).toNat
  have hc : (h : ℤ) = lower - upper := Int.toNat_of_nonneg (by omega)
  have hh : 0 < h := by omega
  let u (i : Fin h) (y : ℤ) : {t // t ∈ s} :=
    ⟨f (upper + 1 + i.val) (a + y), hf.2.2 _ _⟩
  obtain ⟨g⟩ := finiteGrid_of_skew_strip (fun x y : {t // t ∈ s} => x.val.S = y.val.N)
    (fun x y => x.val.E = y.val.W) h hh (b-a) u (by
      intro i hi y
      have hv := torusPred_val i
      simp [hi] at hv
      have he : upper + 1 + ((torusPred i).val : ℤ) + 1 = upper + 1 + i.val := by omega
      simpa only [u, he] using hf.1 (upper + 1 + (torusPred i).val) (a + y)) (by
      intro i y
      simpa [u, add_assoc] using hf.2.1 (upper + 1 + i.val) (a + y)) (by
      intro y hy
      have hl : upper + 1 + ((h-1 : ℕ) : ℤ) = lower := by omega
      have he : a + (y + (b-a)) = b + y := by omega
      simpa only [u, hl, he, Nat.cast_zero, add_zero] using
        (seam y hy).symm.trans (hf.1 upper (a + y)))
  obtain ⟨p, ht, w, hpos, wpos, ns, ew, ph, pw⟩ := g.periodic_plane
  exact ⟨fun r c => (p r c).val, ht, w, ⟨ns, ew, fun r c => (p r c).property⟩,
    hpos, wpos, fun r c => congrArg Subtype.val (ph r c),
    fun r c => congrArg Subtype.val (pw r c)⟩

end PeriodicDomino.Wang
