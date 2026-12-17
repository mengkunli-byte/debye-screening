import DBLaplacian

/-! Local singular and smooth sources, shared by the lattice and continuum. -/
open MeasureTheory
noncomputable section
namespace Debye

def Test.times (u v : Test) : Test :=
  ⟨fun y => u.1 y * v.1 y, u.2.1.mul v.2.1, u.2.2.mul_right⟩

structure GreenCut (x : Plane) (R : ℝ) where
  pos : 0 < R
  χ : Test
  L : Test
  top : ∀ y, sep y x ≤ R/2 → χ.1 y = 1
  base : ∀ y, R ≤ sep y x → χ.1 y = 0
  range : ∀ y, 0 ≤ χ.1 y ∧ χ.1 y ≤ 1
  ring : ∀ y, R/3 ≤ sep y x → sep y x ≤ 2*R → L.1 y = -Real.log (sep y x)

namespace GreenCut
variable {x : Plane} {R : ℝ} (C : GreenCut x R)

def g : Test := (((C.χ.times C.L).lap).plus
  ((C.χ.times C.L.lap).scale (-1))).scale ((2*Real.pi)⁻¹)

def T (ε : ℝ) (y : Plane) := C.χ.1 y * (-Real.log (max ε (sep y x)))

def E : ℝ := (2*Real.pi)⁻¹ * ∫ y, (C.L.1 y)^2 *
  (((C.χ.dir Test.e₁).1 y)^2 + ((C.χ.dir Test.e₂).1 y)^2)

end GreenCut
end Debye
