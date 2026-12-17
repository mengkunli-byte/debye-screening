import DBRatioResponseMark
open MeasureTheory Finset
noncomputable section
namespace Debye

lemma SqBound.less {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {M : ℝ} (h : SqBound μ f M)
    (hg : Measurable g) (he : ∀ x, |g x| ≤ f x) : SqBound μ g M := by
  have hp (x) : g x^2 ≤ f x^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (he x) 2
  have hi : Integrable (fun x => g x^2) μ := h.int.mono'
    (hg.pow_const _).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hp x)
  exact ⟨h.nn,(memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hi,
    (integral_mono hi h.int hp).trans h.bound⟩

namespace Grid
open Onsager Poisson
variable {n : ℕ} {d q bK z a S : ℝ}

def baseH (d bK : ℝ) := Real.exp (bK/2)*Shell.baseCost d 1 (Shell.margin d)
lemma baseH_pos (d bK : ℝ) : 0 < baseH d bK := by unfold baseH Shell.baseCost; positivity

lemma phase_close (x y : ℝ) : ‖phase x - phase y‖ ≤ 2 * |x-y| := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.sub_im,phase,mul_comm Complex.I,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  rw [two_mul]
  exact add_le_add (Real.abs_cos_sub_cos_le _ _) (Real.abs_sin_sub_sin_le _ _)

def phaseWave (α : ℝ) (θ : Heights n) (i : Site n) := (α:ℂ) * phase (θ i)

lemma phase_read (α : ℝ) (θ u : Heights n) :
    (wave (phaseWave α θ) u).re = weightPhase α θ u := by
  simp only [wave,phaseWave,mul_assoc,←phase_add,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    weightPhase,mul_sum]
  simp only [phase,mul_comm Complex.I,Complex.exp_ofReal_mul_I_re]

lemma phase_read_delta (α : ℝ) (θ φ u : Heights n) :
    (wave (phaseWave α φ - phaseWave α θ) u).re = weightPhase α φ u - weightPhase α θ u := by
  rw [←phase_read,←phase_read]
  simp only [wave,Pi.sub_apply,sub_mul,sum_sub_distrib,Complex.sub_re]

def changeK (d q z bK S : ℝ) :=
  baseH d bK * (32 * |z| * S) * (3*rowCost q)

lemma change_nonneg (he : q < 1) (hS : 0 ≤ S) :
    0 ≤ changeK d q z bK S := by
  have := baseH_pos d bK
  have := rowCost_pos he
  unfold changeK; positivity

theorem change_estimate (hd : 0 < d) (hq : d < q) (hu : 1+d ≤ q+q)
    (he : q < 1) (hn : 0 < n) (ha : 0 < a) (hl : 1 ≤ n*a) (hh : n*a ≤ S) :
    ChangeCost n d (act d z bK a) a (changeK d q z bK S) := by
  intro θ φ t v h
  have hs := (zero_lt_one.trans_le hl).trans_le hh
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ amplitude d bK a := by unfold amplitude; positivity
  let L := 32*|z| *S*(a*|t|)
  let b := phaseWave (act d z bK a) φ - phaseWave (act d z bK a) θ
  have hb (i : Site n) : ‖b i‖ ≤ amplitude d bK a * (L * pointLoad v i * siteMass i) := by
    have ht := dist_nn (node i) (node v)
    have hδ := (le_div_iff₀ (show 0 < 1+Poisson.dist (node i) (node v) by positivity)).mpr (h i)
    simp only [b,Pi.sub_apply,phaseWave,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left ((phase_close _ _).trans (mul_le_mul_of_nonneg_left hδ
      (by norm_num))) (abs_nonneg _)).trans ?_
    rw [act,abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg (sq_nonneg a)]
    calc
      _ = amplitude d bK a * ((32*|z| *(n*a)*(a*|t|)) * pointLoad v i * siteMass i) := by
        unfold pointLoad siteMass
        field_simp; ring
      _ ≤ _ := by
        have hf := zero_le_one.trans (pointLoad_one v i)
        have hg := mass_nonneg i
        unfold L
        gcongr
  have := Grid_normal hd n
  have hx := point_wave hd hq hu he hn ha (show 0 ≤ L by unfold L;positivity)
    (baseH_pos d bK).le
    (Shell.bare_D (n:=n) 0 bK hd (hd.trans hq) ha zero_lt_one hl) b v hb
  rw [show baseH d bK * L * (3*rowCost q) = changeK d q z bK S * (a * |t|) by
    unfold changeK L;ring] at hx
  apply hx.less ((weightPhase_cont φ).sub (weightPhase_cont θ)).measurable
  intro x
  rw [Pi.sub_apply,←phase_read_delta]
  exact Complex.abs_re_le_norm _

end Grid
end Debye
