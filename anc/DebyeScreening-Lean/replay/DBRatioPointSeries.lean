import DBRatioMarkScore
open MeasureTheory Filter Finset
open scoped Classical
noncomputable section
namespace Debye.Grid.Anchor
open Onsager

variable {n k : ℕ} {A V : ℝ}
variable {ρ : Measure (Heights n)} [IsProbabilityMeasure ρ]

def front (V : ℝ) (i : Site n) (θ u : Heights n) : ℂ :=
  V * phase (θ i + u i)

def factor (A V : ℝ) (i : Site n) (k : ℕ) (θ u : Heights n) :=
  front V i θ u * ((weightPhase A θ u : ℂ)^k)

def tick (A V : ℝ) (i : Site n) (r : Fin (k+1)) (s : Bool) (x : Site n) : ℝ :=
  if r = 0 then (if s ∧ x = i then V else 0) else A/2

def gain (A V : ℝ) (i : Site n) (s : Fin (k+1) → Bool) (j : Fin (k+1) → Site n) :=
  ∏ r,tick A V i r (s r) (j r)

def angle (s : Fin k → Bool) (j : Fin k → Site n) (u : Heights n) :=
  ∑ r,charge (s r)*u (j r)

def drum (s : Fin k → Bool) (j : Fin k → Site n) (ρ : Measure (Heights n)) :=
  ∫ u,phase (angle s j u) ∂ρ

def strike (ρ : Measure (Heights n)) (A V : ℝ) (i : Site n) (k : ℕ) (θ : Heights n) :=
  ∫ u,factor A V i k θ u ∂ρ

def mean (ρ : Measure (Heights n)) (A V : ℝ) (i : Site n) (θ : Heights n) :=
  ∫ u,Real.exp (weightPhase A θ u) • front V i θ u ∂ρ

lemma phase_cos (t : ℝ) :
    phase t + phase (-t) = (2:ℂ) * (Real.cos t:ℂ) := by
  rw [two_mul]
  apply Complex.ext <;>
    simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      phase,mul_comm Complex.I,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
      Real.sin_neg,Real.cos_neg,add_neg_cancel,add_zero]

lemma tape (A V : ℝ) (i : Site n) (k : ℕ) (θ u : Heights n) :
    factor A V i k θ u =
      ∏ r : Fin (k+1),∑ s : Bool,∑ x : Site n,
        (tick A V i r s x:ℂ) * phase (charge s*(θ x+u x)) := by
  rw [Fin.prod_univ_succ,factor]
  congr 1
  · simp [tick,charge,front,ite_mul,apply_ite Complex.ofReal]
  rw [←show (∏ _ : Fin k,((weightPhase A θ u):ℂ)) =
    (weightPhase A θ u : ℂ)^k by simp]
  refine prod_congr rfl fun r _ => ?_
  rw [Fintype.sum_bool,←sum_add_distrib,weightPhase,mul_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [tick,Fin.succ_ne_zero,↓reduceIte,charge,Bool.false_eq_true,neg_one_mul,one_mul,
    ←mul_add,phase_cos]
  push_cast;ring

theorem factor_formula (A V : ℝ) (i : Site n) (k : ℕ) (θ u : Heights n) :
    factor A V i k θ u =
      ∑ s : Fin (k+1) → Bool, ∑ j : Fin (k+1) → Site n,
        ((gain A V i s j:ℂ) * phase (angle s j θ)) * phase (angle s j u) := by
  rw [tape,prod_univ_sum,Fintype.piFinset_univ]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_univ_sum,Fintype.piFinset_univ]
  refine sum_congr rfl fun j _ => ?_
  simp only [gain,angle,prod_mul_distrib,Complex.ofReal_prod,phase_sum,mul_add,phase_add,
    mul_assoc]

theorem strike_formula (A V : ℝ) (i : Site n) (k : ℕ) (θ : Heights n) :
    strike ρ A V i k θ =
      ∑ s : Fin (k+1) → Bool, ∑ j : Fin (k+1) → Site n,
        ((gain A V i s j:ℂ) * phase (angle s j θ)) * drum s j ρ := by
  have hi (s : Fin (k+1) → Bool) (j : Fin (k+1) → Site n) :
      Integrable (fun u => ((gain A V i s j:ℂ) * phase (angle s j θ)) * phase (angle s j u)) ρ := by
    apply Integrable.const_mul
    refine (integrable_const (1:ℝ)).mono' ?_ (ae_of_all _ fun x => (phase_norm _).le)
    apply Continuous.aestronglyMeasurable
    unfold phase angle
    fun_prop
  unfold strike
  simp_rw [factor_formula]
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ (fun j _ => hi s j)]
  refine sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi s j)]
  simp only [integral_const_mul,drum]

omit [IsProbabilityMeasure ρ] in
theorem drum_grid (s : Fin k → Bool) (j : Fin k → Site n) (a : ℝ) :
    drum s j ρ = charArray ρ (arraySource 0 a (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 s j) := by
  simp only [drum,charArray,angle,source_read,univ_eq_empty,sum_empty,zero_add]

lemma angle_gap {θ φ : Heights n} {δ : ℝ} (h : ∀ i, |θ i - φ i| ≤ δ)
    (s : Fin k → Bool) (j : Fin k → Site n) :
    ‖phase (angle s j θ) - phase (angle s j φ)‖ ≤ 2*(k:ℝ)*δ := by
  apply (phase_close _ _).trans
  rw [angle,angle,←sum_sub_distrib,mul_assoc]
  rw [show (k:ℝ)*δ = ∑ _ : Fin k,δ by simp]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [←mul_sub,abs_mul]
  cases s i <;> simpa [charge] using h (j i)

end Debye.Grid.Anchor
