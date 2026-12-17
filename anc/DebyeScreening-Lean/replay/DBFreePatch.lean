import DBShiftLift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid
variable {n : ℕ} {d : ℝ}

lemma rotate_integral {f : ℝ → ℝ} (hf : Function.Periodic f (2*Real.pi)) (r : ℝ) :
    (∫ x, f (x+r) ∂angleLaw) = ∫ x, f x ∂angleLaw := by
  rw [angleLaw,integral_smul_measure,integral_smul_measure]
  congr 1
  rw [←intervalIntegral.integral_of_le (show (0:ℝ) ≤ 2*Real.pi by positivity),
    ←intervalIntegral.integral_of_le (show (0:ℝ) ≤ 2*Real.pi by positivity),
    intervalIntegral.integral_comp_add_right]
  simpa [add_comm (2*Real.pi)] using hf.intervalIntegral_add_eq r 0

def common (x : Heights n) (r : ℝ) : Heights n := fun i => x i + r

lemma quotient_nonneg (p : Site n) (hd : 0 < d) (f : Heights n → ℝ) (hf : Continuous f)
    (hp : ∀ x, Function.Periodic (fun r => f (common x r)) (2*Real.pi))
    (hi : Integrable (fun y : Heights n × ℝ => f (common y.1 y.2))
       ((anchor p d).law.prod angleLaw))
    (h : ∀ s : ℝ, 0 ≤ ∫ x, f (common x s) ∂(anchor p d).law) :
    0 ≤ ∫ y, f y ∂quotientBare p d := by
  have := (anchor p d).prob (anchored p d hd)
  have hm : Continuous (readFree (n:=n)) := by unfold readFree centered averageH; fun_prop
  rw [quotientBare,integral_map hm.aemeasurable hf.aestronglyMeasurable]
  by_cases hi' : Integrable (fun x => f (readFree x)) ((anchor p d).law.prod angleLaw)
  · rw [integral_prod _ hi']
    have he (x : Heights n) : (∫ r, f (readFree (x,r)) ∂angleLaw) =
        ∫ r, f (common x r) ∂angleLaw := by
      refine Eq.trans ?_ (rotate_integral (hp x) (-averageH x))
      exact integral_congr_ae (Filter.Eventually.of_forall fun r => congrArg f (by
        ext; simp [common,readFree,centered]; ring))
    simp_rw [he]
    apply le_trans _ (integral_prod _ hi).le
    rw [integral_prod_symm _ hi]
    exact integral_nonneg h
  · rw [integral_undef hi']

lemma free_moment_le (p : Site n) (hd : 0 < d) (A : ℝ)
    (u : Heights n) (hu : ∑ i, u i = 0) (M : ℝ)
    (h : ∀ s : ℝ, 0 ≤ ∫ x, Real.exp ((box n d A 0 .N).phaseSum (common x s)) *
       ((fieldSum u (common x s))^2 - M) ∂(anchor p d).law) :
    M ≤ ∫ x, (fieldSum u x)^2 ∂freeLaw p d A := by
  let B := box n d A 0 .N
  let f : Heights n → ℝ := fun x => Real.exp (B.phaseSum x) * ((fieldSum u x)^2 - M)
  have hc : Continuous f := by unfold f RealBox.phaseSum fieldSum; fun_prop
  have hs (x : Heights n) (s : ℝ) : fieldSum u (common x s) = fieldSum u x := by
    simp [fieldSum,common,mul_add,sum_add_distrib,←sum_mul,hu]
  have hp (x : Heights n) : Function.Periodic (fun r => f (common x r)) (2*Real.pi) := by
    intro t
    simp only [f,hs]
    simp [RealBox.phaseSum,common,←add_assoc]
  have ii := (anchor p d).prob (anchored p d hd)
  have hj := freeLaw_prob p hd A
  have ho : Integrable (fun x => (fieldSum u x)^2) ((anchor p d).law) := by
    exact (memLp_finsetSum univ (fun i _ =>
      ((anchor p d).coord_L2 (anchored p d hd) i).const_mul (u i))).integrable_sq
  have hi : Integrable (fun y : Heights n × ℝ => f (common y.1 y.2))
      ((anchor p d).law.prod angleLaw) := by
    have hl : Integrable (fun y : Heights n × ℝ => (fieldSum u y.1)^2 - M)
      ((anchor p d).law.prod angleLaw) :=
      (Integrable.comp_fst_iff (show angleLaw ≠ 0 from NeZero.ne _)).2
        (ho.sub (integrable_const M))
    have hmeas : Continuous (fun y : Heights n × ℝ => f (common y.1 y.2)) :=
      hc.comp (show Continuous (fun y : Heights n × ℝ => common y.1 y.2) by
        unfold common; fun_prop)
    refine (hl.norm.const_mul (Real.exp B.budget)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with y
    simp only [f,norm_mul,hs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    exact B.phaseSum_le _
  have h0 := quotient_nonneg p hd f hc hp hi h
  have hiu : Integrable (fun x => (fieldSum u x)^2) (freeLaw p d A) := by
    simpa only [fieldSum, mul_comm] using freeLaw_integrable p hd A u hu
  have he : (∫ _, M ∂freeLaw p d A) = M := by simp
  rw [← sub_nonneg, ← he,←integral_sub hiu (integrable_const M)]
  simp only [freeLaw,integral_tilted,smul_eq_mul,div_mul_eq_mul_div]
  rw [integral_div]
  exact div_nonneg h0 (integral_nonneg fun _ => (Real.exp_pos _).le)


lemma free_of_patch {ι : Type} [Fintype ι] (B : RealBox ι) (hb : B.Grounded)
    (p : Site n) (hd : 0 < d) (A : ℝ) (ha : 0 ≤ A)
    (hab : ∀ i, A ≤ B.activity i) (e : ι ↪ Site n)
    (hcost : ∀ x, (anchor p d).q (Order.ext e x) ≤ B.q x)
    (v : Heights n) (hv : ∑ i, v i = 0) :
    (∫ x, (fieldSum (v ∘ e) x)^2 ∂B.law) ≤
    ∫ x, (fieldSum v x)^2 ∂freeLaw p d A := by
  apply free_moment_le p hd A v hv
  intro s
  let D := box n d A 0 .N
  let f : Heights n → ℝ := fun y => Real.exp (D.phaseSum (common y s)) *
      ((fieldSum v (common y s))^2 - (∫ x,(fieldSum (v ∘ e) x)^2 ∂B.law))
  have hc : Continuous f := by
    unfold f common RealBox.phaseSum fieldSum
    fun_prop
  apply Order.lifted_nonneg hb (anchored p d hd) _ hcost f hc
  intro z
  have he (x : ι → ℝ) :
      common (Order.ext e x + z) s = Order.ext e x + common z s := by
    ext
    simp [common,add_assoc]
  unfold f
  simp_rw [he]
  exact Order.input_risk B D hb e (fun _ => ha) hab v _

end Debye.Grid

