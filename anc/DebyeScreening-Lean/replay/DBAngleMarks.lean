import DBAngleGluing
import DBUvProd

/-! Passing the paired character inequalities to signed vertex products.
All cut positions have a common interior integration region. -/
open MeasureTheory Finset Set
open scoped Classical
noncomputable section
namespace Debye.Angular
open Grid Contour
variable {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {μ : Measure Ω} {X : Ω → Probe → ℝ} {ν : Measure Ψ} {Y : Ψ → Probe → ℝ}
    {Q R T : Square} {b c : Wall} {d ε : ℝ} {k : ℕ}
    {s : Fin k → Bool} {w : Fin k → Weight}

def packets (s : Fin k → Bool) (ε : ℝ) (y : Fin k → Plane) : Frame :=
  ⟨k,fun i => .circle (y i) ε,fun i => sgn (s i)⟩

lemma packets_apply (s : Fin k → Bool) (ε : ℝ) (y : Fin k → Plane) (x : Probe → ℝ) :
    (packets s ε y).apply x = ∑ i,Grid.charge (s i) * x (.circle (y i) ε) := by
  simp [packets, Frame.apply, sgn, Grid.charge,apply_ite]
  rfl

lemma packets_fits (b c : Wall) {y : Fin k → Plane} (s : Fin k → Bool)
    (he : 0 < ε) (hq : ∀ i, y i ∈ Q.core ε) (hr : ∀ i, y i ∈ R.core ε) :
    Fits b Q c R (packets s ε y) (packets s ε y) (∑ i,sgn (s i)) := by
  constructor <;> simp [compatible,Frame.linear,Frame.apply,packets,Probe.read,hq,hr,he,
    Real.circleAverage_const] <;> intro <;> rfl

lemma tilt_eq (μ : Measure Ω) (t f : Ω → ℝ) :
    (∫ x,f x ∂μ.tilted t) = average μ t f := by
  rw [integral_tilted,average,←integral_div]
  simp only [smul_eq_mul,mul_div_assoc, mul_comm]

lemma real_weight {v : Weight} (hv : Marks.Positive v) (x : Plane) : ((v x).re:ℂ) = v x := by
  exact Complex.ext rfl (hv x).1.symm

lemma pos_weight (hw : ∀ i,Marks.Positive (w i)) (y : Fin k → Plane) :
    markedWeight s w y = ((∏ i,(w i (y i)).re : ℝ):ℂ) := by
  rw [Complex.ofReal_prod]
  apply prod_congr rfl
  intro i _
  rw [signed,←real_weight (hw i) (y i)]
  simp

lemma cut_restrict (w : Weight) (hq : tsupport w.toFun ⊆ Q.core ε)
    (hr : tsupport w.toFun ⊆ R.core ε) (x : Probe → ℝ) :
    regularized Q d ε w x = regularized R d ε w x := by
  have hv (y : Plane) (hy : y ∉ tsupport w.toFun) : w y * phase (x (.circle y ε)) = 0 :=
    mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hy) _
  rw [regularized,regularized,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => hv y (mt (@hq y) hy)),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => hv y (mt (@hr y) hy))]

def product (Q : Square) (d ε : ℝ) (s : Fin k → Bool) (w : Fin k → Weight)
    (X : Ω → Probe → ℝ) (x : Ω) := Marks.obs s w (cut Q d ε (X x))

def integrand (ε : ℝ) (s : Fin k → Bool) (w : Fin k → Weight) (X : Ω → Probe → ℝ)
    (y : Fin k → Plane) (x : Ω) := (∏ i,(w i (y i)).re) * cosRead (packets s ε y) X x

lemma product_repr (hg : GaussianBox b Q d μ X) (he : 0 < ε)
    (hw : ∀ i, Marks.Positive (w i)) (s : Fin k → Bool)
    (T : Square) (x : Ω) :
    product T d ε s w X x = (ε^(-d))^k *
      ∫ y,integrand ε s w X y x ∂cores T ε k := by
  have := cores_finite T ε k
  let h (y : Fin k → Plane) :=
    markedWeight s w y * phase (∑ i,Grid.charge (s i)*X x (.circle (y i) ε))
  have hi : Integrable h (cores T ε k) := by
    obtain ⟨C,hC⟩ := markedWeight.bdd s w
    refine (integrable_const C).mono' (((markedWeight.measurable s w).mul
      ((hg.circ_meas he s).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    simp only [h,norm_mul,phase_norm,mul_one]
    exact hC _
  rw [product,Marks.obs,vertex_cut, Complex.smul_re,smul_eq_mul,
    show (∫ y,h y ∂cores T ε k).re = ∫ y,(h y).re ∂cores T ε k from (integral_re hi).symm]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [h,integrand,cosRead,packets_apply,pos_weight hw,Complex.re_ofReal_mul,
    phase,mul_comm Complex.I,Complex.exp_ofReal_mul_I_re]

lemma integrand_int (hg : GaussianBox b Q d μ X) (he : 0 < ε)
    (s : Fin k → Bool) (w : Fin k → Weight) (T : Square)
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] :
    Integrable (Function.uncurry (integrand ε s w X)) ((cores T ε k).prod ρ) := by
  have := cores_finite T ε k
  choose B hB using fun i => (w i).bdd
  have hM : Measurable (Function.uncurry (integrand ε s w X)) := by
    unfold Function.uncurry integrand cosRead
    simp_rw [packets_apply]
    apply Measurable.mul
    · exact Finset.measurable_prod _ fun i _ =>
        Complex.continuous_re.measurable.comp ((w i).meas.comp
          ((measurable_pi_apply i).comp (measurable_fst (α := Fin k → Plane) (β := Ω))))
    apply Measurable.cos
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul
      ((hg.2.2.1 _ he).comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst)))
  refine (integrable_const (∏ i,B i)).mono' hM.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  simp only [Function.uncurry,integrand,norm_mul,norm_prod]
  refine (mul_le_of_le_one_right (by positivity) (cosRead.norm ..)).trans ?_
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
    (Complex.abs_re_le_norm _).trans (hB i _)


lemma raw_mean_le (hg : GaussianBox b Q d μ X) (hh : GaussianBox c R d ν Y)
    (he : 0 < ε) (hw : ∀ i, Marks.Positive (w i)) (s : Fin k → Bool) (T : Square)
    {t : Ω → ℝ} {r : Ψ → ℝ} (ht : Integrable (fun x => Real.exp (t x)) μ)
    (hr : Integrable (fun x => Real.exp (r x)) ν)
    (h : ∀ y : Fin k → Plane, (∀ i, y i ∈ T.core ε) →
      average μ t (cosRead (packets s ε y) X) ≤ average ν r (cosRead (packets s ε y) Y)) :
    (∫ x, product T d ε s w X x ∂μ.tilted t) ≤
      ∫ x, product T d ε s w Y x ∂ν.tilted r := by
  have := hg.1
  have := hh.1
  have := isProbabilityMeasure_tilted ht
  have := isProbabilityMeasure_tilted hr
  have := cores_finite T ε k
  have h₁ := integrand_int hg he s w T (μ.tilted t)
  have h₂ := integrand_int hh he s w T (ν.tilted r)
  simp_rw [product_repr hg he hw s T, product_repr hh he hw s T]
  rw [integral_const_mul,integral_const_mul,←integral_integral_swap h₁,←integral_integral_swap h₂]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono_ae h₁.integral_prod_left h₂.integral_prod_left
  filter_upwards [ae_cores T ε k] with y hy
  simp only [integrand,Function.uncurry,integral_const_mul,tilt_eq]
  exact mul_le_mul_of_nonneg_left (h y hy) (prod_nonneg fun i _ => (hw i (y i)).2)

end Debye.Angular
