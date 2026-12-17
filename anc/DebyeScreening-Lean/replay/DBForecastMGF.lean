import DBForecast
open Finset MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory ENNReal
noncomputable section
namespace Debye.Grid
open Shell
variable {n m k J : ℕ} {d σ e ε:ℝ}

lemma wave_mgf (b:Site n) (hd:0<d) (hσ:0≤σ) (f:Sensor.Observable (Site n))
    (t:ℝ) :
    (∫⁻x,ENNReal.ofReal (Real.exp (t* f x)) ∂waveGaussian b hd σ) =
      ENNReal.ofReal (Real.exp (f (waveCov b hd σ f)*t^2/2)) := by
  have : IsProbabilityMeasure (waveGaussian b hd σ) := Order.geom_prob _
  let u := f.toContinuousLinearMap
  have hl : HasLaw u (gaussianReal 0 ⟨f (waveCov b hd σ f),wave_pos b hd hσ f⟩)
      (waveGaussian b hd σ) :=
    ⟨u.continuous.aemeasurable,(wave_signal b hd hσ).image (wave_pos b hd hσ) u⟩
  have he : mgf f (waveGaussian b hd σ) t = Real.exp (f (waveCov b hd σ f)*t^2/2) := by
    have hg := mgf_gaussianReal hl t
    rw [zero_mul,zero_add] at hg
    exact hg
  have hi := (mgf_pos_iff (X:=f) (μ:=waveGaussian b hd σ) (t:=t)).mp (he.symm ▸ Real.exp_pos _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x=>(Real.exp_pos _).le)]
  exact congrArg ENNReal.ofReal he

lemma wave_abs_mgf (b:Site n) (hd:0<d) (hσ:0≤σ) (f:Sensor.Observable (Site n))
    {C:ℝ} (hc:f (waveCov b hd σ f) ≤ C) (t:ℝ) :
    (∫⁻x,ENNReal.ofReal (Real.exp (t*|f x|)) ∂waveGaussian b hd σ) ≤
      ENNReal.ofReal (2*Real.exp (C*t^2)) := by
  have hf := f.continuous_of_finiteDimensional
  have h (x:Heights n) : ENNReal.ofReal (Real.exp (t*|f x|)) ≤
      ENNReal.ofReal (Real.exp (t*f x)) + ENNReal.ofReal (Real.exp ((-t)*f x)) := by
    rcases le_total 0 (f x) with h|h
    · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (by positivity)
    · rw [abs_of_nonpos h, mul_neg, ←neg_mul]; exact le_add_of_nonneg_left (by positivity)
  refine (lintegral_mono h).trans ?_
  rw [lintegral_add_left (by fun_prop),wave_mgf b hd hσ f t,wave_mgf b hd hσ f (-t),
    neg_sq, ← ENNReal.ofReal_add (by positivity) (by positivity), ←two_mul]
  have h1 := wave_pos b hd hσ f
  gcongr
  nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg t),
     mul_nonneg h1 (sq_nonneg t)]

lemma shift_grad {T:Site m ↪ Site n} {p:Site n} (ht:Translated T p)
    (x:Heights n) : grad (x ∘ T) ≤ grad x := by
  change (∑ e ∈ bonds m, diffCost x (T e.1,T e.2)) ≤ _
  refine cost_inj (t:=bonds m) x (fun e => (T e.1,T e.2)) ?_ ?_
  · intro e he
    apply (mem_bonds _).mpr
    have h := (mem_bonds _).mp he
    rw [step,(ht _).1,(ht _).2,(ht _).1,(ht _).2]
    unfold step at h
    omega
  · intro e _ f _ h
    exact Prod.ext (T.injective (congrArg Prod.fst h)) (T.injective (congrArg Prod.snd h))

def meanL (m:ℕ) : Sensor.Observable (Site m) :=
    ((m:ℝ)^2)⁻¹ • ∑i,LinearMap.proj i

lemma meanL_apply (x:Heights m) : meanL m x = fullMean x := by
  simp [meanL,fullMean,div_eq_mul_inv,mul_comm]

def incL (T:Site (4*m) ↪ Site n) (a:Bool) : Sensor.Observable (Site n) :=
   (meanL m).comp (patchMap ((tile m a (!a)).trans T)) -
    (meanL m).comp (patchMap ((tile m false false).trans T))

lemma incL_apply (T:Site (4*m) ↪ Site n) (a:Bool) (x:Heights n) :
    incL T a x = coarseInc m a (patchMap T x) := by
  rw [incL, LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    meanL_apply,meanL_apply]
  rfl

lemma subsquare (T:Site m ↪ Site n) (hm:0<m) (x:Heights n) :
    (m:ℝ)^2*(fullMean (x ∘ T))^2 ≤ ∑i,x i^2 := by
  refine (site_jensen hm _).trans ?_
  change (∑i, x (T i)^2) ≤ _
  rw [← sum_map univ T (fun j => x j^2)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

lemma incL_raw (T:Site (4*m) ↪ Site n) (hm:0<m) (a:Bool) (x:Heights n) :
   (m:ℝ)^2*(incL T a x)^2 ≤ 4*∑ i,x i^2 := by
  have h := subsquare ((tile m a (!a)).trans T) hm x
  have h' := subsquare ((tile m false false).trans T) hm x
  let g b c := block m b c (x ∘ T)
  rw [incL_apply]
  change (m:ℝ)^2*(g a (!a)-g false false)^2 ≤ _
  change (m:ℝ)^2*(g a (!a))^2 ≤ _ at h
  change (m:ℝ)^2*(g false false)^2 ≤ _ at h'
  nlinarith only [h,h',sq_nonneg ((m:ℝ)*(g a (!a)+g false false))]

lemma dual_bases (f:Sensor.Observable (Site n)) {C:ℝ} (hC:0≤C)
    (h:∀x:Heights n, f x ^2 ≤ C * ∑ i,x i^2) :
      ∑ i,f ((Pi.basisFun ℝ (Site n)) i)^2 ≤ C := by
  let y := fun i => f ((Pi.basisFun ℝ (Site n)) i)
  have he : f y = ∑i,y i^2 := by rw [Order.f_basis]; simp [y,sq]
  have hs := h y
  rw [he] at hs
  change (∑i,y i^2)≤_
  by_contra! hh
  have hn : 0<∑i,y i^2 := hC.trans_lt hh
  nlinarith only [hs,mul_lt_mul_of_pos_right hh hn]

lemma incL_energy {T:Site (4*m) ↪ Site n} {p:Site n} (ht:Translated T p)
    (hm:0<m) (a:Bool) (x:Heights n) :
    incL T a x ^ 2 ≤ 256*grad x := by
  let y := x ∘ T
  let z := fun i => fullMean y - y i
  have h := incL_raw (Function.Embedding.refl (Site (4*m))) hm a z
  rw [incL_apply] at h ⊢
  change (m:ℝ)^2 * (block m a (!a) z - block m false false z)^2 ≤ _ at h
  have hh (b c:Bool) : block m b c z = fullMean y - block m b c y := mean_diff hm _ _
  rw [hh,hh,sub_sub_sub_cancel_left,sub_sq_comm] at h
  have he : ∑i,z i^2 = ∑i,(y i-fullMean y)^2 :=
     sum_congr rfl (fun i _ => sub_sq_comm _ _)
  have hv := cell_poincare (show 0<4*m by omega) y
  push_cast at hv
  have hg : grad y≤grad x := shift_grad ht x
  rw [he] at h
  change (block m a (!a) y - block m false false y)^2 ≤ _
  apply le_of_mul_le_mul_left _ (show 0<(m:ℝ)^2 by positivity)
  nlinarith only [h,hv,mul_le_mul_of_nonneg_left hg (sq_nonneg (m:ℝ))]

def incBudget (d σ:ℝ) := 256/stiffness d + σ*4
theorem incL_var {T:Site (4*m) ↪ Site n} {p:Site n} (ht:Translated T p) (hm:0<m)
    (b:Site n) (hd:0<d) (hσ:0≤σ) (a:Bool) :
   incL T a (waveCov b hd σ (incL T a)) ≤ incBudget d σ := by
  rw [wave_value]
  have hs : 0<stiffness d := by unfold stiffness; positivity
  refine add_le_add (dual_from_primal (anchored _ _ hd) _ _ (by positivity) ?_)
    (mul_le_mul_of_nonneg_left (dual_bases _ (by norm_num) ?_) hσ)
  · intro x
    rw [anchor_base,mul_add,←mul_assoc,div_mul_cancel₀ _ hs.ne']
    exact (incL_energy ht hm a x).trans (le_add_of_nonneg_right (by positivity))
  · intro x
    refine le_trans ?_ (incL_raw T hm a x)
    exact le_mul_of_one_le_left (sq_nonneg _)
      (one_le_pow₀ (by exact_mod_cast hm : (1:ℝ)≤m))

end Debye.Grid

