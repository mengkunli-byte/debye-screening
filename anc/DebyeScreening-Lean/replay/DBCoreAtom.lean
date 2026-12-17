import DBAtomMixed
import DBUvNeumann
import DBGreenMatch

/-! Physical normalization and the angle at a moving lattice source.
Dirichlet has no angle. On the free grid it is retained, including for
real sources whose discrete integral is not exactly zero. -/
open MeasureTheory Filter Topology Real Finset
noncomputable section
namespace Debye.Grid
open Onsager Radial

variable {d bK : ℝ} {q : Square} {b : Wall} {k l n : ℕ}

/-- This constant is independent of the box, of boundary conditions,
and of all observations. -/
def renorm (d : ℝ) := 2*d*Pot.drift

def bareGrid (b : Wall) (d : ℝ) (q : Square) (N : ℕ) : Measure (Heights (order q N)) :=
  if b = .D then (box (order q N) d 0 0 .D).law else quotientBare (seed q N) d

lemma bareGrid_prob (b : Wall) (q : Square) (hd : 0 < d) (N : ℕ) :
    IsProbabilityMeasure (bareGrid b d q N) := by
  unfold bareGrid
  split
  · exact (real_law (order q N) d 0 0 .D hd le_rfl (Or.inl rfl)).2.1
  · exact quotientBare_prob _ hd

lemma bareGrid_major (b : Wall) (q : Square) (bK : ℝ) {t : ℝ} (hd : 0<d) (ht : 0<t) :
    ∃ B : ℝ, 0≤B ∧ ∀ᶠ N in atTop, BareMajorant (bareGrid b d q N) q.center
      (mesh N) d bK (walls t) (kernel t) B (d/t) := by
  refine ⟨exp (bK/2)*Shell.baseCost d q.radius (Shell.margin d),
    by have := q.pos; unfold Shell.baseCost; positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  have ha : 0 < mesh N := by unfold mesh; positivity
  unfold bareGrid
  split
  · intro k
    exact Shell.bare_D q.center bK hd ht ha q.pos (mesh_len q hn).1
  · intro k
    exact Shell.bare_N (seed q N) q.center bK hd ht ha q.pos (mesh_len q hn).1

def angleWall (b : Wall) (z : ℝ) := if b = .D then (1:ℂ) else angleChar z

lemma angleWall_cont (b : Wall) : Continuous (angleWall b) := by
  unfold angleWall
  by_cases e : b = .D
  · simpa only [angleWall,e,ite_true] using (continuous_const (X:=ℝ) (y:=(1:ℂ)))
  have h : Continuous (fun z : ℝ => ∫ θ, phase (θ*z) ∂angleLaw) :=
    continuous_of_dominated (bound:=fun _ => (1:ℝ))
      (fun z => (show Continuous (fun θ : ℝ => phase (θ*z)) by unfold phase; fun_prop).aestronglyMeasurable)
      (fun z => Eventually.of_forall fun θ => (phase_norm _).le)
      (integrable_const _)
      (Eventually.of_forall fun θ => by unfold phase; fun_prop)
  simpa only [integral_angle,angleWall,e,ite_false] using h

lemma bareGrid_char (hd : 0 < d) (hb : b ≠ .P) (v : Heights (order q n)) :
    ∃ t : ℝ, IsLUB (scores b d v) t ∧
      charArray (bareGrid b d q n) v = (Real.exp (-t/2) : ℂ) * angleWall b (∑ i, v i) := by
  cases b with
  | D =>
    refine ⟨_,scores_D hd v,?_⟩
    rw [angleWall,ite_eq_left rfl,mul_one]
    exact charArray_bare _ (grounded _ d 0 0 .D hd le_rfl (Or.inl rfl)) v
  | N =>
    refine ⟨_,scores_N hd (seed q n) v,?_⟩
    exact charArray_free _ _ hd v
  | P => exact (hb rfl).elim

def marks (s : Fin k → Bool) := fun i => charge (s i)

lemma marks_sum (s : Fin k → Bool) : (∑ i, (marks s i)^2) = (k:ℝ) := by
  simp [marks,Shell.charge_sq]

lemma scaled_gaussian (d κ : ℝ) {a : ℝ} (ha : 0 < a) (s : Fin k → Bool) (t : ℝ) (z : ℂ) :
    (amplitude d (2*d*κ) a)^k • ((exp (-t/2):ℂ) * z) =
      (exp (-(t + 2*d*(∑ i, (marks s i)^2)*(log a-κ))/2):ℂ) * z := by
  rw [marks_sum,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,amplitude,
    Real.rpow_def_of_pos ha,← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add]
  congr 3
  ring

lemma charged_source (q : Square) (N : ℕ) (c : Fin l → ℝ) (f : Fin l → Test)
    (s : Fin k → Bool) (j : Fin k → Row q N) :
    arraySource q.center (mesh N) c f s j = charged q N (comb f c) j (marks s) := by
  ext i
  simp only [arraySource,charged,testArray,comb,marks,mul_sum]
  congr 1
  apply sum_congr rfl
  intro r _
  ring

lemma total_charged (q : Square) (f : Test) (p : ∀ N, Fin k → Row q N) (c : Fin k → ℝ) :
    Tendsto (fun N => ∑ i, charged q N f (p N) c i) atTop
      (𝓝 ((∫ y in q.inside, f.1 y) + ∑ i,c i)) := by
  refine ((scalar_sum q f.2.1.continuous).add_const (∑ i,c i)).congr ?_
  intro N
  simp only [charged,testArray,sum_add_distrib,mul_sum]
  congr 1
  rw [sum_comm]
  simp

end Debye.Grid
