import DBMassDepth
/-! A positive pulse at one sign controls an ordered difference at the opposite
sign. This avoids squaring a UV-divergent deterministic activity budget. -/
noncomputable section
open Finset Real MeasureTheory
namespace Debye.Mass
open RealBox Grid

lemma twopulse {r u j k A B F G Z W q η D : ℝ}
    (he : 0 ≤ η) (_hd : 0 ≤ D) (hu : 0 ≤ u) (hu' : u ≤ D) (hr : u ≤ r)
    (hF : F ≤ G) (hq : 0 ≤ q) (hw : 0 ≤ W)
    (h₁ : |W - (1-η*G)| ≤ 2*q) (h₂ : |Z - (1-η*F)| ≤ 2*q)
    (h₃ : |W*r - (B-η*k)| ≤ 2*D*q) (h₄ : |Z*u - (A-η*j)| ≤ 2*D*q) :
    η * (k-j) ≤ B-A+D*η*(G-F)+8*D*q := by
  have h0 : η*(G-F)+4*q ≥ 0 := by
    have := sub_nonneg.mpr hF
    positivity
  have h : Z-W ≤ η*(G-F)+4*q := by linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2]
  have hh := (mul_le_mul_of_nonneg_right h hu).trans (mul_le_mul_of_nonneg_left hu' h0)
  linarith only [hh,mul_le_mul_of_nonneg_left hr hw,(abs_le.mp h₃).2,(abs_le.mp h₄).1]

variable {n : ℕ} {d s t a D L T η : ℝ} {w : Heights n}

lemma small_tail (hd : 0 < d) (hs : 0 < s) (hst : s ≤ t) (ha : 0 ≤ a)
    (hD : 0 ≤ D) (hc : Stamp n d a t D) (hw : 0 ≤ w) (hw' : ∀ i,w i ≤ 1)
    (hL : ∑ i,w i ≤ L) (hT : 0 < T) (ht' : T ≤ 1) (htd : T*L*D ≤ 1/2)
    (he : 0 ≤ η) (he' : η ≤ T) (i : Site n) :
    let μ := (box n d a s .N).law
    |depth μ a w (-η) - (1-η*tab μ a w)| ≤ 2*(η/T)^2 ∧
    |depth μ a w (-η) * spot (tuned d s (profile a w (-η))).law a i -
      (spot μ a i-η*tag μ a w i)| ≤ 2*D*(η/T)^2 := by
  let μ := (box n d a s .N).law
  have hi : IsProbabilityMeasure μ := prob _ (tuned_ground hd hs (fun _ => a : Heights n))
  have hm := meter_meas a w
  have hb (x : Heights n) : ‖(meter a w).phaseSum x‖ ≤ (meter a w).budget :=
    (Real.norm_eq_abs _).le.trans (phase_abs _ _)
  have hmn := moment_nonneg hd hs (a:=fun _ : Site n => a) (fun _ => ha)
    (meter a w) (show 0 ≤ (meter a w).activity from fun j => mul_nonneg ha (hw j))
  have hz := depth_cap hd hs hst ha hD hc hw hw' hL hT ht' htd
  constructor
  · have hn (k : ℕ) : 0 ≤ ∫x,(1:ℝ)*(meter a w).phaseSum x^k ∂μ := by
      simpa only [fieldSum,Pi.zero_apply,zero_mul,sum_const_zero,cos_zero,tuned_const,μ] using! hmn k 0
    have hh := pay_tail (μ:=μ) (f:=fun _ => (1:ℝ)) measurable_const
      (fun _ => le_refl ‖(1:ℝ)‖) hm hb hn hT he he'
    simp only [one_mul,integral_const,probReal_univ,one_smul] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left hz (sq_nonneg _)).trans_eq (mul_comm _ _))
  · let f (x : Heights n) := a*cos (x i)
    have hn (k : ℕ) : 0 ≤ ∫x,f x*(meter a w).phaseSum x^k ∂μ := by
      have h := hmn k (Pi.single i 1)
      simp_rw [one_field] at h
      simp only [f,mul_assoc,integral_const_mul]
      exact mul_nonneg ha h
    have hb' (x : Heights n) : ‖f x‖ ≤ a := by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ha]
      exact mul_le_of_le_one_right ha (abs_cos_le_one _)
    have hh := pay_tail (μ:=μ) (f:=f) (by unfold f;fun_prop) hb' hm hb hn hT he he'
    have hu : note μ a w T i ≤ 2*D := by
      obtain ⟨hp,hq⟩ := profile_cap ha hw hw'
        (show |T| ≤ 1 from (abs_of_pos hT).le.trans ht')
      rw [note_eq hd hs a T w i]
      exact mul_le_mul hz (hc.cap hd hs hst ha hp hq i)
        (spot_nonneg hd hs ha hp i) (by norm_num)
    rw [←note_eq hd hs a (-η) w i]
    exact hh.trans ((mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans_eq (mul_comm _ _))

theorem pulse_tag (hd : 0 < d) (hs : 0 < s) (hst : s ≤ t) (ha : 0 ≤ a)
    (hD : 0 ≤ D) (hc : Stamp n d a t D) (hw : 0 ≤ w) (hw' : ∀ i,w i ≤ 1)
    (hL : ∑ i,w i ≤ L) (hT : 0 < T) (ht' : T ≤ 1) (htd : T*L*D ≤ 1/2)
    (he : 0 ≤ η) (he' : η ≤ T) (i : Site n) :
    let μ := (box n d a s .N).law
    let ν := (box n d a t .N).law
    η*(tag ν a w i-tag μ a w i) ≤ spot ν a i-spot μ a i +
      D*η*(tab ν a w-tab μ a w)+8*D*(η/T)^2 := by
  let μ := (box n d a s .N).law
  let ν := (box n d a t .N).law
  have ht := hs.trans_le hst
  have hi : IsProbabilityMeasure μ := prob _ (tuned_ground hd hs (fun _ => a : Heights n))
  have hj : IsProbabilityMeasure ν := prob _ (tuned_ground hd ht (fun _ => a : Heights n))
  have hF : tab μ a w ≤ tab ν a w := by
    rw [tab_eq,tab_eq]
    exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
      (spot_order hd hs hst ha (u:=fun _ : Site n => a) (fun _ => ha) le_rfl j) (hw j))
  have hh := small_tail hd hs hst ha hD hc hw hw' hL hT ht' htd he he' i
  have hh' := small_tail hd ht le_rfl ha hD hc hw hw' hL hT ht' htd he he' i
  obtain ⟨hp,hq⟩ := profile_cap ha hw hw' (show |-η| ≤ 1 by
    rw [abs_neg,abs_of_nonneg he];exact he'.trans ht')
  exact twopulse he hD (spot_nonneg hd hs ha hp i) (hc.cap hd hs hst ha hp hq i)
    (spot_order hd hs hst ha hp le_rfl i) hF (sq_nonneg _) (depth_pos hd ht a (-η) w).le
    hh'.1 hh.1 hh'.2 hh.2

end Debye.Mass

