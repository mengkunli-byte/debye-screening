import DBGreenTerms
import DBEvaluate

/-! The centering constants of a smooth test and a configuration of
interior circles agree exactly with those of its smooth replacement. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.GreenCut
open Radial

variable {k : ℕ} {R a d : ℝ} {b : Wall} {q : Square} {f : Test}
  {x : Fin k → Plane} (C : ∀ i, GreenCut (x i) R) {c : Fin k → ℝ}

lemma support_ball {p : Plane} (hp : p ∈ q.core R) :
    {y | sep y p ≤ R} ⊆ q.inside := by
  intro y hy
  change ‖y - q.center‖ < q.radius
  change ‖p - q.center‖ + R < q.radius at hp
  rw [← dist_eq_norm] at hp ⊢
  exact (dist_triangle y p q.center).trans_lt (by linarith [(sep_ge _ _).trans (show sep y p ≤ R from hy)])

lemma int_in {u : Test} (hu : tsupport u.1 ⊆ q.inside) (h : Plane → ℝ) :
    (∫ y in q.inside, u.1 y * h y) = ∫ y, u.1 y * h y := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hu h)),zero_mul]

lemma test_read (u : Test) :
    (Probe.test f).read q (centerProbe b q u) =
    (∫ y in q.inside, u.1 y * f.1 y) - (∫ y in q.inside, f.1 y) * Energy.offset b q u := by
  rw [Probe.read,Energy.center_eq]
  simp only [mul_sub]
  rw [integral_sub (f.int_mul _ u.diff.continuous).integrableOn
    (f.integrable.integrableOn.mul_const _),integral_mul_const]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

lemma weighted (u : Test) (b : Wall) (q : Square) (f : Test) (c : Fin k → ℝ) :
    (∫ y in q.inside, u.1 y * (f.1 y - avg b q f c)) =
    (∫ y in q.inside, u.1 y * f.1 y) - ((∫ y in q.inside, f.1 y)+∑ i, c i)*Energy.offset b q u := by
  simp only [mul_sub]
  rw [integral_sub (u.int_mul _ f.diff.continuous).integrableOn
    (u.integrable.integrableOn.mul_const _),integral_mul_const]
  unfold avg Energy.offset
  split
  · ring
  rw [setAverage_eq,smul_eq_mul,div_eq_mul_inv]
  ring

lemma circular_eq (ha : 0 < a) (h : a < R/4) (hx : ∀ i, x i ∈ q.core R)
    (b : Wall) (f : Test) (c : Fin k → ℝ) (u : Test) :
    circular b q f x c a u = (∫ y in q.inside, u.1 y * (f.1 y - avg b q f c)) +
        ∑ i, c i * mean (x i) a u.1 := by
  have hr (i) : x i ∈ q.core a := by
    have ht := hx i
    unfold Square.core at ht ⊢
    simp only [mem_ofPred_eq] at ht ⊢
    linarith
  unfold circular
  rw [weighted,test_read]
  simp only [read_mean ha (hr _),Energy.offset,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  ring

lemma g_read {p : Plane} (D : GreenCut p R) (hp : p ∈ q.core R) (u : Test) :
    (Probe.test D.g).read q (centerProbe b q u) =
    (∫ y, u.1 y * D.g.1 y) - Energy.offset b q u := by
  have hg := D.g_support.trans (support_ball hp)
  have hi : (∫ y in q.inside, D.g.1 y) = 1 := by
    refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero ?_) D.g_integral
    intro y hy
    exact image_eq_zero_of_notMem_tsupport fun h => hy (hg h)
  rw [test_read,hi,one_mul]
  congr 1
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport (f:=D.g.1) (fun h => hy (hg h)),mul_zero]

lemma smooth_eq (hx : ∀ i, x i ∈ q.core R) (b : Wall) (f : Test) (c : Fin k → ℝ) (u : Test) :
    (Probe.test (smooth f C c)).read q (centerProbe b q u) =
    (∫ y in q.inside, u.1 y * (f.1 y - avg b q f c)) +
        ∑ i, c i * (∫ y, u.1 y * (C i).g.1 y) := by
  let v := centerProbe b q u
  have hI (i) : IntegrableOn (fun y => c i * ((C i).g.1 y * v y)) q.inside :=
    ((C i).g.int_mul v (Energy.center_cont ..)).integrableOn.const_mul _
  have he : (Probe.test (smooth f C c)).read q v =
      (Probe.test f).read q v + ∑ i, c i * (Probe.test (C i).g).read q v := by
    change (∫ y in q.inside, (f.1 y + ∑ i, c i * (C i).g.1 y) * v y) = _
    simp only [add_mul,Finset.sum_mul,mul_assoc]
    rw [integral_add (f.int_mul v (Energy.center_cont ..)).integrableOn
      (integrable_finsetSum _ (fun i _ => hI i)),integral_finsetSum _ (fun i _ => hI i)]
    simp only [integral_const_mul,Probe.read]
  dsimp only [v] at he
  rw [he,weighted,test_read]
  simp only [g_read (C _) (hx _) u,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  ring

end Debye.GreenCut
