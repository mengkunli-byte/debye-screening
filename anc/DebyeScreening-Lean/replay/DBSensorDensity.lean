import DBSensorShift
open MeasureTheory Finset
noncomputable section
namespace Debye.Sensor
open Grid
def damp (D : ℝ) (k : ℕ) := Real.exp (-((2*D+4)*(k:ℝ)^2))
def attenuation (w : ℕ → ℝ) (D : ℝ) (k : ℕ) := w 0 / w k * damp D k

structure Controlled (w : ℕ → ℝ) (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  upper : w 0 ≤ Real.exp D
  lower : ∀ k : ℕ, Real.exp (-(D*(k:ℝ)^2)) ≤ w k

def term (b : ℕ → ℝ) (n : ℕ) (x : ℝ) := (2*b (n+1))*Real.cos (((n:ℝ)+1)*x)
def density (b : ℕ → ℝ) (x : ℝ) := 1 + ∑' n, term b n x
def major (n : ℕ) : ℝ := (1/2)*(1/4)^n

lemma major_sum : HasSum major (2/3) := by
  convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).mul_left (1/2) using 1
  · rfl
  · norm_num

variable {w : ℕ → ℝ} {D : ℝ} (h : Controlled w D)
include h
lemma Controlled.pos (k : ℕ) : 0 < w k := (Real.exp_pos _).trans_le (h.lower k)

lemma Controlled.atten (k : ℕ) (hk : k ≠ 0) :
    0 ≤ attenuation w D k ∧ attenuation w D k ≤ (1/4)^k := by
  constructor
  · exact mul_nonneg (div_nonneg (h.pos _).le (h.pos _).le) (Real.exp_pos _).le
  · have hh : (k:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) k
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk)
    have ha := div_le_div₀ (Real.exp_pos _).le h.upper (Real.exp_pos _) (h.lower k)
    apply le_trans (mul_le_mul_of_nonneg_right ha (Real.exp_pos (-((2*D+4)*(k:ℝ)^2))).le)
    rw [←Real.exp_sub,←Real.exp_add]
    apply le_trans (b:=Real.exp ((k:ℝ)*(-4)))
    · rw [Real.exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_left (hk'.trans hh) h.nonneg,hh]
    rw [Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<1/4)]
    norm_num
    linarith [Real.add_one_le_exp (4:ℝ)]

lemma Controlled.atten_zero : attenuation w D 0 = 1 := by
  simp [attenuation,damp,(h.pos 0).ne']

lemma Controlled.term_bound (n : ℕ) (x : ℝ) : ‖term (attenuation w D) n x‖ ≤ major n := by
  obtain ⟨h0,h1⟩ := h.atten (n+1) (by omega)
  rw [term, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * attenuation w D (n+1))]
  apply le_trans (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
  apply le_trans (mul_le_mul_of_nonneg_left h1 zero_le_two)
  rw [major,pow_succ]
  exact le_of_eq (by ring)

lemma Controlled.continuous : Continuous (density (attenuation w D)) :=
  continuous_const.add <| continuous_tsum (by intro n; unfold term; fun_prop)
    major_sum.summable h.term_bound

lemma Controlled.range (x : ℝ) :
    1/3 ≤ density (attenuation w D) x ∧ density (attenuation w D) x ≤ 5/3 := by
  have hs : Summable (fun n => ‖term (attenuation w D) n x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => h.term_bound n x)
      major_sum.summable
  have hm := (norm_tsum_le_tsum_norm hs).trans
      ((hs.tsum_le_tsum (fun n => h.term_bound n x) major_sum.summable).trans_eq major_sum.tsum_eq)
  rw [Real.norm_eq_abs,abs_le] at hm
  unfold density
  constructor <;> linarith

omit h

lemma angle_orth (z : ℤ) : (∫ t, phase ((z:ℝ)*t) ∂angleLaw) = if z=0 then 1 else 0 := by
  simp_rw [mul_comm (z:ℝ)]
  rw [integral_angle]
  by_cases hz : z=0
  · simp [hz]
  · simp [hz, angleChar_nonzero hz]

lemma angle_zero (k : ℕ) :
    (∫ t, phase ((k:ℝ)*t) ∂angleLaw) = if k=0 then 1 else 0 := by
  simpa using angle_orth (k:ℤ)

lemma orth_term (b : ℕ → ℝ) (n k : ℕ) :
    (∫ t, (term b n t : ℂ) * phase (k*t) ∂angleLaw) =
      if k=n+1 then (b k : ℂ) else 0 := by
  let hi (z : ℤ) : Integrable (fun t => phase ((z:ℝ)*t)) angleLaw :=
    (integrable_const (1:ℝ)).mono' (Continuous.aestronglyMeasurable
      (by unfold phase; fun_prop)) (ae_of_all _ (fun t => (phi_norm _).le))
  have hh (x : ℝ) : (↑(2*Real.cos x):ℂ) = phase x + phase (-x) := by
    rw [phi_neg, Complex.add_conj,phase,mul_comm Complex.I,Complex.exp_ofReal_mul_I_re]
  have he (t : ℝ) : (term b n t : ℂ) * phase (k*t) =
      (b (n+1):ℂ) * (phase ((((k:ℤ)+n+1:ℤ):ℝ)*t) + phase ((((k:ℤ)-n-1:ℤ):ℝ)*t)) := by
    rw [term,show 2*b (n+1)*Real.cos (((n:ℝ)+1)*t) =
        b (n+1)*(2*Real.cos (((n:ℝ)+1)*t)) by ring,Complex.ofReal_mul,hh,mul_assoc,
        add_mul,phi_mul,phi_mul]
    push_cast
    rw [show ((n:ℝ)+1)*t+k*t = ((k:ℝ)+n+1)*t by ring,
        show -(((n:ℝ)+1)*t)+k*t = ((k:ℝ)-n-1)*t by ring]
  simp_rw [he]
  rw [integral_const_mul, integral_add (hi _) (hi _),angle_orth,angle_orth,
     ite_eq_right (by omega : (k:ℤ)+n+1 ≠ 0), zero_add]
  by_cases hh : k=n+1
  · rw [ite_eq_left hh,ite_eq_left (by omega),mul_one,hh]
  · rw [ite_eq_right hh,ite_eq_right (by omega),mul_zero]

include h

lemma Controlled.harmonic (k : ℕ) :
    (∫ x, (density (attenuation w D) x : ℂ) * phase ((k:ℝ)*x) ∂angleLaw) =
    (attenuation w D k : ℂ) := by
  let b := attenuation w D
  let F (n : ℕ) (x : ℝ) := (term b n x : ℂ) * phase (k*x)
  let G (x : ℝ) := phase (k*x)
  have hi : Integrable G angleLaw :=
    (integrable_const (1:ℝ)).mono' (Continuous.aestronglyMeasurable
      (by unfold G phase; fun_prop)) (ae_of_all _ (fun _ => (phi_norm _).le))
  have hh (n : ℕ) (x : ℝ) : ‖F n x‖ ≤ major n := by
    unfold F
    rw [norm_mul,phi_norm,mul_one, Complex.norm_real]
    exact h.term_bound n x
  have ij (n) : Integrable (F n) angleLaw :=
    (integrable_const (major n)).mono' (Continuous.aestronglyMeasurable
      (by unfold F term phase; fun_prop)) (ae_of_all _ (hh n))
  have hu : Summable (fun n => ∫ x, ‖F n x‖ ∂angleLaw) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => by simpa using integral_mono (ij n).norm (integrable_const _) (hh n))
      major_sum.summable
  have he (x : ℝ) : (density b x:ℂ) * phase ((k:ℝ)*x) = G x + ∑' n, F n x := by
    rw [density, Complex.ofReal_add, Complex.ofReal_one,Complex.ofReal_tsum,add_mul,
        one_mul, ←tsum_mul_right]
  change (∫ x, (density b x:ℂ) * phase ((k:ℝ)*x) ∂angleLaw) = _
  simp_rw [he]
  have hi' : Integrable (fun x => ∑' n, F n x) angleLaw := by
    refine (integrable_const (2/3:ℝ)).mono' ?_ ?_
    · exact Continuous.aestronglyMeasurable <| continuous_tsum
        (by intro n; unfold F term phase; fun_prop) major_sum.summable hh
    · filter_upwards with x
      have hs := Summable.of_nonneg_of_le (fun n => norm_nonneg (F n x))
        (fun n => hh n x) major_sum.summable
      exact (norm_tsum_le_tsum_norm hs).trans
        ((hs.tsum_le_tsum (fun n => hh n x) major_sum.summable).trans_eq major_sum.tsum_eq)
  rw [integral_add hi hi',←integral_tsum_of_summable_integral_norm ij hu]
  unfold G F
  simp_rw [angle_zero, orth_term]
  cases k with
  | zero => simp [h.atten_zero]
  | succ m => simp [b,eq_comm]

theorem Controlled.density_mass : (∫ x, density (attenuation w D) x ∂angleLaw) = 1 := by
  have ht := h.harmonic 0
  rw [h.atten_zero] at ht
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa [phase] using ht

end Debye.Sensor

