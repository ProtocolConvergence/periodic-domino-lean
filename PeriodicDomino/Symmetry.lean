module

public import PeriodicDomino.Basic

@[expose] public section

namespace PeriodicDomino.Wang

/-- Reflect a tile left to right: swap west and east, keeping north and south. -/
def Tile.mirror (t : Tile) : Tile := ⟨t.E, t.N, t.S, t.W⟩

@[simp] theorem Tile.mirror_mirror (t : Tile) : t.mirror.mirror = t := rfl

/-- Reflect a grid across column zero, mirroring each tile as well as its position. -/
def mirrorGrid (f : ℤ → ℤ → Tile) (r c : ℤ) : Tile := (f r (-c)).mirror

theorem IsTiling.mirror {s : Finset Tile} {f : ℤ → ℤ → Tile} (hf : IsTiling s f) :
    IsTiling (s.image Tile.mirror) (mirrorGrid f) := by
  refine ⟨fun r c => hf.1 r (-c), ?_, fun r c => Finset.mem_image.mpr ⟨_, hf.2.2 r (-c), rfl⟩⟩
  intro r c
  simpa [mirrorGrid, Tile.mirror, show -(c+1)+1 = -c by omega] using (hf.2.1 r (-(c+1))).symm

theorem HasPeriodicTiling.mirror {s : Finset Tile} (hp : HasPeriodicTiling s) :
    HasPeriodicTiling (s.image Tile.mirror) := by
  obtain ⟨f, h, w, hf, hh, hw, pr, pc⟩ := hp
  refine ⟨mirrorGrid f, h, w, hf.mirror, hh, hw,
    fun r c => congrArg Tile.mirror (pr r (-c)), ?_⟩
  intro r c
  have eq := pc r (-(c+w))
  rw [show -(c+(w:ℤ))+w = -c by omega] at eq
  exact congrArg Tile.mirror eq.symm

@[simp] theorem hasPeriodicTiling_mirror_iff (s : Finset Tile) :
    HasPeriodicTiling (s.image Tile.mirror) ↔ HasPeriodicTiling s :=
  ⟨fun h => by simpa [Finset.image_image, Function.comp_def] using h.mirror,
   fun h => h.mirror⟩

/-- Turn a tile 90 degrees clockwise (north goes to east). -/
def Tile.rotate (t : Tile) : Tile := ⟨t.S, t.W, t.E, t.N⟩

@[simp] theorem Tile.rotate_four (t : Tile) : t.rotate.rotate.rotate.rotate = t := rfl

def rotateGrid (f : ℤ → ℤ → Tile) (r c : ℤ) : Tile := (f (-c) r).rotate

theorem IsTiling.rotate {s : Finset Tile} {f : ℤ → ℤ → Tile} (hf : IsTiling s f) :
    IsTiling (s.image Tile.rotate) (rotateGrid f) := by
  refine ⟨fun r c => hf.2.1 (-c) r, ?_, fun r c => Finset.mem_image.mpr ⟨_, hf.2.2 (-c) r, rfl⟩⟩
  intro r c
  simpa [rotateGrid, Tile.rotate, show -(c+1)+1 = -c by omega] using (hf.1 (-(c+1)) r).symm

theorem HasPeriodicTiling.rotate {s : Finset Tile} (hp : HasPeriodicTiling s) :
    HasPeriodicTiling (s.image Tile.rotate) := by
  obtain ⟨f, h, w, hf, hh, hw, pr, pc⟩ := hp
  refine ⟨rotateGrid f, w, h, hf.rotate, hw, hh,
    fun r c => congrArg Tile.rotate (pc (-c) r), ?_⟩
  intro r c
  have eq := pr (-(c+h)) r
  rw [show -(c+(h:ℤ))+h = -c by omega] at eq
  exact congrArg Tile.rotate eq.symm

@[simp] theorem hasPeriodicTiling_rotate_iff (s : Finset Tile) :
    HasPeriodicTiling (s.image Tile.rotate) ↔ HasPeriodicTiling s :=
  ⟨fun h => by simpa [Finset.image_image, Function.comp_def] using h.rotate.rotate.rotate,
   fun h => h.rotate⟩

/-- Transpose across the main diagonal: a clockwise turn followed by a left-right mirror. -/
def Tile.transpose : Tile → Tile := Tile.mirror ∘ Tile.rotate

theorem Tile.transpose_eq_mirror_comp_rotate : Tile.transpose = Tile.mirror ∘ Tile.rotate := rfl

def transposeGrid (f : ℤ → ℤ → Tile) (r c : ℤ) : Tile := (f c r).transpose

theorem IsTiling.transpose {s : Finset Tile} {f : ℤ → ℤ → Tile} (hf : IsTiling s f) :
    IsTiling (s.image Tile.transpose) (transposeGrid f) := by
  have eq : mirrorGrid (rotateGrid f) = transposeGrid f := by
    funext r c
    simp [mirrorGrid, rotateGrid, transposeGrid, Tile.transpose]
  rw [← eq, Tile.transpose_eq_mirror_comp_rotate]
  simpa only [Finset.image_image] using hf.rotate.mirror

@[simp] theorem hasPeriodicTiling_transpose_iff (s : Finset Tile) :
    HasPeriodicTiling (s.image Tile.transpose) ↔ HasPeriodicTiling s := by
  rw [Tile.transpose_eq_mirror_comp_rotate]
  simpa only [Finset.image_image] using
    (hasPeriodicTiling_mirror_iff (s.image Tile.rotate)).trans (hasPeriodicTiling_rotate_iff s)

end PeriodicDomino.Wang
