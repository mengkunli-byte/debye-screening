import DBRecoverable

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory ENNReal
noncomputable section
namespace Debye.Grid
variable {n N:ℕ} {d σ:ℝ}

lemma wave_linear (b:Site n) (hd:0<d) (hσ:0≤σ) (f:Sensor.Observable (Site n)) :
    Integrable (fun x => (f x)^2) (waveGaussian b hd σ) ∧
    (∫x, (f x)^2 ∂waveGaussian b hd σ) = f (waveCov b hd σ f) := by
  have := wave_gaussian b hd hσ
  let u := f.toContinuousLinearMap
  have hm := (wave_signal b hd hσ).mean (wave_pos b hd hσ) u
  have hv := (wave_signal b hd hσ).var (wave_pos b hd hσ) u
  rw [variance_eq_integral u.continuous.aemeasurable, hm] at hv
  simp only [sub_zero] at hv
  exact ⟨(IsGaussian.memLp_dual _ u 2 (by norm_num)).integrable_sq,hv⟩

lemma wave_neutral (b:Site n) (hd:0<d) (hσ:0≤σ) (v:Heights n) (hz:(∑ i,v i)=0)
    (hn:n≤N) :
    (∫⁻x, ENNReal.ofReal ((fieldSum v x)^2) ∂waveGaussian b hd σ) ≤
         ENNReal.ofReal ((4*(N:ℝ)^2/stiffness d+σ)*∑ i,v i^2) := by
  have hs : 0<stiffness d := by unfold stiffness; positivity
  have hp : 0<n := b.1.pos
  let f := RealBox.source v
  have hi := wave_linear b hd hσ f
  have he : fieldSum v = fun x => f x := funext fun x => (RealBox.source_apply _ _).symm
  rw [he,←ofReal_integral_eq_lintegral_ofReal hi.1 (ae_of_all _ fun _ => sq_nonneg _),
    hi.2,wave_value,add_mul]
  refine ENNReal.ofReal_le_ofReal (add_le_add (dual_from_primal (anchored _ _ hd)
      _ _ (by positivity) ?_) (mul_le_mul_of_nonneg_left (dual_bases _ (by positivity) ?_) hσ))
  · intro x
    have hx : f x = ∑i,v i*(x i-fullMean x) := by
      simp only [f,RealBox.source_apply,mul_sub,sum_sub_distrib,←sum_mul,hz,zero_mul,sub_zero]
    rw [hx]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [mul_assoc _ (∑ i,v i^2),mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (cell_poincare hp x).trans ?_
    rw [anchor_base,mul_add,←mul_assoc,div_mul_cancel₀ _ hs.ne']
    have hg : 0 ≤ Shell.grad x := sum_nonneg (fun i _ => sq_nonneg _)
    exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
  · intro x
    rw [RealBox.source_apply]
    exact sum_mul_sq_le_sq_mul_sq _ _ _

def tinyPrice (d σ:ℝ) (N:ℕ) := (4*(N:ℝ)^2/stiffness d+σ) + 2*(N:ℝ)^2
lemma tiny_wave (b:Site n) (hd:0<d) (hσ:0≤σ) (v:Heights n)
    (hz:(∑i,v i)=0 ∨ (∑i,v i)=1) (hn:n≤N) (t:ℝ) :
    (∫⁻x, ENNReal.ofReal (chargeLoss (∑i,v i) (fieldSum v (fun i=>x i+t)-0)) ∂waveGaussian b hd σ) ≤
        ENNReal.ofReal (tinyPrice d σ N*∑i,v i^2) := by
  have := wave_gaussian b hd hσ
  rcases hz with hz|hz
  · have he (x:Heights n) : fieldSum v (fun i=>x i+t)=fieldSum v x := by
      simp only [fieldSum,mul_add,sum_add_distrib,←sum_mul,hz,zero_mul,add_zero]
    simp only [chargeLoss,hz,ite_true,sub_zero,he]
    refine (wave_neutral b hd hσ v hz hn).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · refine (lintegral_mono (g:=fun _ => ENNReal.ofReal 2) ?_).trans ?_
    · intro x
      simp only [hz,chargeLoss,one_ne_zero,ite_false]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.neg_one_le_cos (fieldSum v (fun i=>x i+t)-0)])
    rw [lintegral_const, measure_univ,mul_one]
    have hw := sum_mul_sq_le_sq_mul_sq univ (fun _ : Site n => (1:ℝ)) v
    simp [hz,←pow_two] at hw
    apply ENNReal.ofReal_le_ofReal
    have hs : 0<stiffness d := by unfold stiffness; positivity
    unfold tinyPrice;rw [add_mul,mul_assoc 2]
    apply le_add_of_nonneg_of_le (by positivity)
    apply le_trans (b:=(2:ℝ)*1) (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact hw.trans (by gcongr)

lemma loss_three {q x a b c:ℝ} (hq:q=0 ∨ q=1)
    (he:∃ u:ℤ,x=a-b-2*Real.pi*c-q*(2*Real.pi)*u) :
     chargeLoss q x ≤ 6*a^2+6*b^2+6*(2*Real.pi)^2*c^2 := by
  obtain ⟨u,rfl⟩ := he
  have h := (loss_period _ hq).zsmul (-u) (a-b-2*Real.pi*c)
  rw [neg_zsmul,zsmul_eq_mul, ←sub_eq_add_neg,mul_comm (u:ℝ)] at h
  rw [h]
  have h' := loss_shift q 0 (a-b-2*Real.pi*c)
  rw [zero_add,show chargeLoss q 0=0 by simp [chargeLoss]] at h'
  refine h'.trans ?_
  nlinarith only [sq_nonneg (a+b),sq_nonneg (a+2*Real.pi*c),sq_nonneg (b-2*Real.pi*c)]

lemma loss_average {q u v w:ℝ} {μ:Measure (Heights n)} {f a b c:Heights n→ℝ}
    (hq:q=0 ∨ q=1) (hf:∀x,∃p:ℤ,f x=a x-b x-2*Real.pi*c x-q*(2*Real.pi)*p)
    (ha:Integrable (fun x=>a x^2) μ ∧ (∫x,a x^2 ∂μ)≤u)
    (hb:Integrable (fun x=>b x^2) μ ∧ (∫x,b x^2 ∂μ)≤v)
    (hc:Integrable (fun x=>c x^2) μ ∧ (∫x,c x^2 ∂μ)≤w) :
    (∫⁻x, ENNReal.ofReal (chargeLoss q (f x)) ∂μ) ≤
      ENNReal.ofReal (6*u + 6*v + 6*(2*Real.pi)^2*w) := by
  have hi : Integrable (fun x=>6*a x^2+6*b x^2+6*(2*Real.pi)^2*c x^2) μ :=
    ((ha.1.const_mul _).add (hb.1.const_mul _)).add (hc.1.const_mul _)
  have hn : 0 ≤ᵐ[μ] (fun x=>6*a x^2+6*b x^2+6*(2*Real.pi)^2*c x^2) :=
    ae_of_all _ (fun x => by dsimp;positivity)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (p:= ∫x,6*a x^2+6*b x^2+6*(2*Real.pi)^2*c x^2 ∂μ) ?_)
  · rw [ofReal_integral_eq_lintegral_ofReal hi hn]
    exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (loss_three hq (hf x))
  · have hib : Integrable (fun x => 6*a x^2+6*b x^2) μ :=
      (ha.1.const_mul _).add (hb.1.const_mul _)
    rw [integral_add hib (hc.1.const_mul _),
      integral_add (ha.1.const_mul _) (hb.1.const_mul _)]
    simp only [integral_const_mul]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha.2 (by norm_num))
      (mul_le_mul_of_nonneg_left hb.2 (by norm_num)))
        (mul_le_mul_of_nonneg_left hc.2 (by positivity))

end Debye.Grid

