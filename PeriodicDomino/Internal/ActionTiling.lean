module

public import PeriodicDomino.Internal.Rules

@[expose] public section

set_option autoImplicit false

namespace PeriodicDomino.Internal

/-- A rectangular periodic action tiling. `color x y` is the southeast output
of the tile at (x,y); its west and north inputs are the adjacent outputs.
The two positive periods make the witness a finite rectangle, periodically
extended to the whole integer plane. This is stronger than one period vector. -/
structure PeriodicActionTiling (ξ : Xi) where
  width : ℕ
  height : ℕ
  width_pos : 0 < width
  height_pos : 0 < height
  color : ℤ → ℤ → Genome
  periodic_x : ∀ x y, color (x + width) y = color x y
  periodic_y : ∀ x y, color x (y + height) = color x y
  action : ∀ x y, (color (x-1) y, color x (y-1), color x y) ∈ ξ

/-- The integer-plane analogue, including negative coordinates. -/
theorem periodic_int_mod {α : Type} (f : ℤ → α) (T : ℤ)
    (hp : Function.Periodic f T) (t : ℤ) : f (t % T) = f t := by
  have h := (hp.zsmul (t / T)) (t % T)
  simpa only [smul_eq_mul, Int.mul_comm (t / T) T, Int.emod_add_mul_ediv] using h.symm

/-- Every stored rule is an available physical spawning action. -/
theorem mem_children_of_rule {ξ : Xi} {a b c : Genome} (h : (a,b,c) ∈ ξ) :
    c ∈ children ξ a b := by
  exact Finset.mem_image.mpr ⟨(a,b,c), Finset.mem_filter.mpr ⟨h, Or.inl ⟨rfl,rfl⟩⟩, rfl⟩

/-- For storage-commutative problems, physical children are stored actions. -/
theorem rule_of_mem_children (p : Problem) (hc : p.commutative)
    {a b c : Genome} (h : c ∈ children p.xi a b) : (a,b,c) ∈ p.xi := by
  obtain ⟨⟨x,y,z⟩, hf, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hf
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hr
  · exact hc _ _ _ hr

namespace PeriodicActionTiling

variable {ξ : Xi} (a : PeriodicActionTiling ξ)

theorem translate_x (x y k : ℤ) : a.color (x + k * a.width) y = a.color x y := by
  have hp : Function.Periodic (fun x => a.color x y) (a.width : ℤ) :=
    fun x => a.periodic_x x y
  simpa only [smul_eq_mul] using (hp.zsmul k) x

theorem translate_y (x y k : ℤ) : a.color x (y + k * a.height) = a.color x y := by
  have hp : Function.Periodic (a.color x) (a.height : ℤ) := a.periodic_y x
  simpa only [smul_eq_mul] using (hp.zsmul k) y

/-- The entire plane is determined by its finite fundamental rectangle. -/
theorem color_mod (x y : ℤ) :
    a.color (x % a.width) (y % a.height) = a.color x y := by
  rw [periodic_int_mod (fun x => a.color x (y % a.height)) (a.width : ℤ)
    (fun x => a.periodic_x x (y % a.height)) x]
  exact periodic_int_mod (a.color x) (a.height : ℤ) (a.periodic_y x) y

end PeriodicActionTiling

end PeriodicDomino.Internal
