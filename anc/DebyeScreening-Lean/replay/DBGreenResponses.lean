import DBGreenPotential

/-! Both responses of a concentrated annular shift. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.GreenCut
open Radial

variable {k : ℕ} {R a d : ℝ} {b : Wall} {q : Square} {f : Test}
  {x : Fin k → Plane} (C : ∀ i, GreenCut (x i) R) {c : Fin k → ℝ}

def volumeTerm (b : Wall) (q : Square) (f : Test) (c : Fin k → ℝ) (a : ℝ) :=
  ∑ i, c i * (∫ y, (C i).T a y * (f.1 y - avg b q f c))

lemma U_vol (ha : 0 < a) (h : a < R/4) (hx : ∀ i, x i ∈ q.core R)
    (b : Wall) (f : Test) (c : Fin k → ℝ) :
    Tendsto (fun n => ∫ y in q.inside, (sumU C c ha n).1 y * (f.1 y - avg b q f c))
      atTop (𝓝 (volumeTerm C b q f c a)) := by
  let F := fun y => f.1 y - avg b q f c
  have hF : Continuous F := f.diff.continuous.sub continuous_const
  refine (tendsto_finsetSum Finset.univ fun i _ =>
    ((C i).u_integral ha h hF).const_mul (c i)).congr (fun n => ?_)
  rw [int_in (sumU_support C hx c ha n)]
  change _ = ∫ y, (∑ i, c i * ((C i).u ha n).1 y) * F y
  simp only [Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (((C i).u ha n).int_mul F hF).const_mul (c i))]
  simp only [integral_const_mul]

lemma U_circular (ha : 0 < a) (h : a < R/4) (hx : ∀ i, x i ∈ q.core R)
    (hs : distinct x R) (b : Wall) (f : Test) (c : Fin k → ℝ) :
    Tendsto (fun n => circular b q f x c a (sumU C c ha n)) atTop
      (𝓝 (volumeTerm C b q f c a - (∑ i, c i ^ 2)*Real.log a)) := by
  have hh := (U_vol C ha h hx b f c).add (tendsto_finsetSum Finset.univ fun i _ =>
     ((C i).u_mean ha h).const_mul (c i ^ 2))
  rw [← Finset.sum_mul,mul_neg,← sub_eq_add_neg] at hh
  refine hh.congr fun n => ?_
  rw [circular_eq ha h hx]
  simp only [mean_U C hs ha h,pow_two,mul_assoc]

lemma U_regularized (ha : 0 < a) (h : a < R/4) (hx : ∀ i, x i ∈ q.core R)
    (hs : distinct x R) (b : Wall) (f : Test) (c : Fin k → ℝ) :
    Tendsto (fun n => regularizedF C b q f c (sumU C c ha n)) atTop
      (𝓝 (volumeTerm C b q f c a - ∑ i, (c i)^2 * (C i).E)) := by
  refine ((U_vol C ha h hx b f c).sub_const _).congr' ?_
  filter_upwards [fine.eventually (gt_mem_nhds (show 0 < R/12 by linarith))] with n hn
  rw [regularizedF,smooth_eq C hx,sub_eq_add_neg,← Finset.sum_neg_distrib]
  simp only [g_U C hs ha h hn,pow_two,mul_neg,mul_assoc]

lemma affine_read (b : Wall) (q : Square) (p : Probe) :
    AffineProbe (fun u => p.read q (centerProbe b q u)) := by
  intro v u t
  have he : centerProbe b q (transTest v u t) =
      fun y => 1*centerProbe b q v y + t * centerProbe b q u y := by
    funext y
    simp only [Energy.center_eq,Energy.offset,transTest,Test.plus,Test.scale]
    split
    · ring
    rw [setAverage_eq,setAverage_eq,setAverage_eq,
      integral_add v.integrable.integrableOn (u.integrable.integrableOn.const_mul _),
      integral_const_mul]
    simp only [smul_eq_mul]
    ring
  dsimp only
  rw [he,Energy.read_mix _ _ (Energy.center_cont ..) (Energy.center_cont ..),one_mul]

lemma affine_circular (b : Wall) (q : Square) (f : Test) (x : Fin k → Plane)
    (c : Fin k → ℝ) (a : ℝ) :
    AffineProbe (circular b q f x c a) := by
  intro v u t
  have he (p : Probe) := affine_read b q p v u t
  simp only [circular,he,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  rw [show (∑ i, c i * (t * (Probe.circle (x i) a).read q (centerProbe b q u))) =
      ∑ i, t * (c i * (Probe.circle (x i) a).read q (centerProbe b q u)) from
    Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _]
  ring

end Debye.GreenCut
