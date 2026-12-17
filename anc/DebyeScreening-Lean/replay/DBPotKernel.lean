import DBPotRemainder

/-! # The infinite lattice potential kernel and its Laplace equation -/
open MeasureTheory Real Set Filter Topology
noncomputable section
namespace Debye.Pot

def freq (x y t : ℝ) :=
  if t ≤ π then (1 - exp (-|y| *speed t) * cos (x*t)) / spread t else 0

def kernel (x y : ℝ) := ∫ t in Ioi 0, freq x y t
def drift := ∫ t in Ioi 0, rem 0 t
def error (x y : ℝ) := ∫ t in Ioi 0, rem |y| t * cos (x*t)

lemma freq_split (x y t : ℝ) :
    freq x y t = model x |y| t + rem 0 t - rem |y| t * cos (x*t) := by
  simp only [freq,model,rem,add_zero,neg_zero,zero_mul,exp_zero,neg_one_mul]
  split <;> ring

lemma err_int (x y : ℝ) :
    IntegrableOn (fun t => rem |y| t * cos (x*t)) (Ioi 0) := by
  apply (rem_int (abs_nonneg y)).norm.mono'
  · exact ((rem_meas _).mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards with t
    rw [norm_mul,Real.norm_eq_abs (cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)

lemma freq_int (x y : ℝ) : IntegrableOn (freq x y) (Ioi 0) := by
  rw [show freq x y = (fun t => model x |y| t + rem 0 t - rem |y| t * cos (x*t)) from
    funext (freq_split _ _)]
  exact (((model_tame x _ (abs_nonneg y)).1).add (rem_int le_rfl)).sub (err_int x y)

theorem kernel_split (x y : ℝ) :
    kernel x y = log ((1+|y|)^2+x^2)/2 + drift - error x y := by
  obtain ⟨hi,he⟩ := model_tame x _ (abs_nonneg y)
  simp_rw [kernel,freq_split]
  have hi' : IntegrableOn (fun t => model x |y| t + rem 0 t) (Ioi 0) :=
    hi.add (rem_int le_rfl)
  rw [integral_sub hi' (err_int x y),
      integral_add hi (rem_int le_rfl),he]
  rfl

@[simp] theorem zero : kernel 0 0 = 0 := by
  simp [kernel,freq]

lemma axial (x t : ℝ) : cos ((x+1)*t) + cos ((x-1)*t) = 2 * cos (x*t) * cos t := by
  rw [add_mul,sub_mul,one_mul,cos_add,cos_sub]
  ring

lemma lateral (y t : ℝ) (ht : 0 < t) (hp : t ≤ π) (hy : y=0 ∨ 1 ≤ |y|) :
    exp (-|y+1| *speed t) + exp (-|y-1| *speed t) =
       (4-2*cos t)*exp (-|y| *speed t) - if y=0 then 2*spread t else 0 := by
  obtain ⟨he,hf⟩ := relation ht hp
  rcases hy with rfl|hy
  · simp only [abs_zero,neg_zero,zero_mul,exp_zero,zero_add,abs_one,neg_one_mul,
      zero_sub,abs_neg,hf,ite_true]
    ring
  have hn : y ≠ 0 := by intro h; norm_num [h] at hy
  rw [ite_eq_right hn]
  rcases le_total y 0 with h|h
  · rw [abs_of_nonpos h] at hy ⊢
    rw [abs_of_nonpos (show y+1 ≤ 0 by linarith),
      abs_of_nonpos (show y-1 ≤ 0 by linarith),neg_neg,neg_neg,neg_neg,
      add_mul,sub_mul,one_mul,exp_add,sub_eq_add_neg,exp_add,he,hf]
    ring
  · rw [abs_of_nonneg h] at hy ⊢
    rw [abs_of_nonneg (show 0 ≤ y+1 by linarith),
      abs_of_nonneg (show 0 ≤ y-1 by linarith),
      show -(y+1)*speed t = -y*speed t + -speed t by ring,
      show -(y-1)*speed t = -y*speed t + speed t by ring,exp_add,exp_add,he,hf]
    ring

lemma edge_eq (x y t : ℝ) (ht : 0 < t) (hy : y=0 ∨ 1 ≤ |y|) :
    4*freq x y t - (freq (x+1) y t+freq (x-1) y t) -
    (freq x (y+1) t+freq x (y-1) t) =
      if t ≤ π then (if y=0 then -2*cos (x*t) else 0) else 0 := by
  by_cases hp : t ≤ π
  · simp only [freq,ite_eq_left hp]
    have hs : spread t ≠ 0 := (spread_pos ht hp).ne'
    have h₁ := congrArg (· * exp (-|y| *speed t)) (axial x t)
    have h₂ := congrArg (· * cos (x*t)) (lateral y t ht hp hy)
    simp only [← mul_div_assoc,← add_div,← sub_div]
    rw [div_eq_iff hs]
    split_ifs at * <;> linarith only [h₁,h₂]
  · simp [freq,hp]

lemma full_cos (x : ℤ) :
    (∫ t in Ioc (0:ℝ) π, cos (x*t)) = if x=0 then π else 0 := by
  rw [← intervalIntegral.integral_of_le pi_pos.le]
  by_cases h : x=0
  · simp [h]
  · have hn : (x:ℝ) ≠ 0 := by exact_mod_cast h
    rw [ite_eq_right h, intervalIntegral.integral_comp_mul_left cos hn,integral_cos]
    simp

lemma lattice_gap (y : ℤ) : (y:ℝ)=0 ∨ 1 ≤ |(y:ℝ)| := by
  rcases eq_or_ne y 0 with he|he
  · exact Or.inl (by simp [he])
  · right
    exact_mod_cast (show 1 ≤ |y| from abs_pos.mpr he)

theorem lap (x y : ℤ) :
    4*kernel x y - (kernel (x+1) y + kernel (x-1) y) -
      (kernel x (y+1) + kernel x (y-1)) =
        if x=0 ∧ y=0 then -2*π else 0 := by
  have h1 := (freq_int x y).integrable.const_mul 4
  have h2 : IntegrableOn (fun t => freq (x+1) y t + freq (x-1) y t) (Ioi 0) :=
    (freq_int _ _).add (freq_int _ _)
  have h3 : IntegrableOn (fun t => freq x (y+1) t + freq x (y-1) t) (Ioi 0) :=
    (freq_int _ _).add (freq_int _ _)
  have h4 : IntegrableOn
      (fun t => 4*freq x y t - (freq (x+1) y t + freq (x-1) y t)) (Ioi 0) :=
    h1.sub h2
  unfold kernel
  rw [← integral_const_mul,← integral_add (freq_int (x+1) y) (freq_int (x-1) y),
    ← integral_add (freq_int x (y+1)) (freq_int x (y-1)),
    ← integral_sub h1 h2,← integral_sub h4 h3]
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi
    (fun t ht => edge_eq x y t ht (lattice_gap y))) ?_
  change (∫ t in Ioi (0:ℝ), (Iic π).indicator
    (fun t:ℝ => if (y:ℝ)=0 then -2*cos (x*t) else 0) t) = _
  rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    inter_comm,Ioi_inter_Iic]
  by_cases hy : y=0
  · simp only [hy,Int.cast_zero,ite_true,and_true]
    rw [integral_const_mul, full_cos]
    split <;> ring
  · simp [hy]

end Debye.Pot
