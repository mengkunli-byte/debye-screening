import DBTestKernel

open MeasureTheory Filter Topology Real Finset
noncomputable section
namespace Debye.Grid
variable {k l n : ℕ}

def atomPhase (a d bK : ℝ) (s : Fin k → Bool)
    (x : Heights n) (j : Fin k → Site n) :=
  (amplitude d bK a)^k • phase (∑ i, charge (s i) * x (j i))

def atomTest (o : Plane) (a : ℝ) (c : Fin l → ℝ) (f : Fin l → Test) (x : Heights n) :=
  phase (∑ i, c i * screen o a x (f i))

def mixedAtom (μ : Measure (Heights n)) (o : Plane) (a d bK : ℝ) (c : Fin l → ℝ)
    (f : Fin l → Test) (s : Fin k → Bool) :=
  jointK μ (atomTest o a c f) (atomPhase a d bK s)

end Debye.Grid
