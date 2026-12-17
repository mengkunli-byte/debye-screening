import DBLogHatBase
/-! The signed triple of radii recovers the value of a bilinear hat
extension exactly; bounded pointwise convergence suffices for the readings. -/
noncomputable section
open Finset MeasureTheory Topology Filter
namespace Debye.Grid
open Radial
variable {n : ℕ}

lemma tri_scale (i j : Fin n) (u : ℝ) (hu : |u| ≤ 1) :
    ∃ a : ℝ, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      tri (i.val + r*u - j.val) = (if j = i then (1:ℝ) else 0) + a*r := by
  have h (r : ℝ) (hr : 0 ≤ r) (ht : r ≤ 1) : |r*u| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hr]
    nlinarith
  by_cases he : j = i
  · subst j
    refine ⟨-|u|,fun r hr ht => ?_⟩
    rw [add_sub_cancel_left,tri,max_eq_right (sub_nonneg.mpr (h r hr ht)),
      abs_mul,abs_of_nonneg hr,ite_eq_left rfl]
    ring
  have hn : j.val ≠ i.val := fun hh => he (Fin.ext hh)
  by_cases hs : i.val+1 = j.val
  · refine ⟨max 0 u,fun r hr ht => ?_⟩
    have hj : (j.val:ℝ)=i.val+1 := by exact_mod_cast hs.symm
    rw [ite_eq_right he,tri,hj,abs_of_nonpos (by linarith [(abs_le.mp (h r hr ht)).2]),
      zero_add,max_mul_of_nonneg _ _ hr,zero_mul]
    congr 1
    ring
  by_cases hs' : j.val+1 = i.val
  · refine ⟨max 0 (-u),fun r hr ht => ?_⟩
    have hj : (i.val:ℝ)=j.val+1 := by exact_mod_cast hs'.symm
    rw [ite_eq_right he,tri,hj,abs_of_nonneg (by linarith [(abs_le.mp (h r hr ht)).1]),
      zero_add,max_mul_of_nonneg _ _ hr,zero_mul]
    congr 1
    ring
  refine ⟨0,fun r hr ht => ?_⟩
  rw [ite_eq_right he,tri,zero_mul,zero_add,max_eq_left]
  rw [sub_nonpos,le_abs]
  by_cases hi : i.val < j.val
  · have hh : (i.val:ℝ)+2 ≤ j.val := by exact_mod_cast (by omega : i.val+2 ≤ j.val)
    right
    linarith [(abs_le.mp (h r hr ht)).2]
  · have hh : (j.val:ℝ)+2 ≤ i.val := by exact_mod_cast (by omega : j.val+2 ≤ i.val)
    left
    linarith [(abs_le.mp (h r hr ht)).1]

lemma interp_three (i : Site n) (f : Heights n) (θ : ℝ) :
    interp f (pt (coord i) (1/4) θ) / 3 - 2*interp f (pt (coord i) (1/8) θ) +
    (8/3)*interp f (pt (coord i) (1/16) θ) = f i := by
  unfold interp
  rw [sum_div,mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  have heq : (∑ j, if j = i then f j else 0) = f i := by simp
  refine Eq.trans ?_ heq
  apply sum_congr rfl
  intro j _
  obtain ⟨a,ha⟩ := tri_scale i.1 j.1 _ (Real.abs_cos_le_one θ)
  obtain ⟨b,hb⟩ := tri_scale i.2 j.2 _ (Real.abs_sin_le_one θ)
  simp only [coord,pt,ha _ (by norm_num : (0:ℝ)≤1/4) (by norm_num),
    ha _ (by norm_num : (0:ℝ)≤1/8) (by norm_num),ha _ (by norm_num : (0:ℝ)≤1/16) (by norm_num),
    hb _ (by norm_num : (0:ℝ)≤1/4) (by norm_num),hb _ (by norm_num : (0:ℝ)≤1/8) (by norm_num),
    hb _ (by norm_num : (0:ℝ)≤1/16) (by norm_num)]
  by_cases h : j = i
  · subst j; simp; ring
  · rw [ite_eq_right h]
    by_cases hh : j.1 = i.1
    · rw [ite_eq_right (show j.2 ≠ i.2 from fun he => h (Prod.ext hh he))]
      ring
    · rw [ite_eq_right hh]
      ring

def tripleRead (x : Plane) (u : Plane → ℝ) :=
  mean x (1/4) u / 3 - 2*mean x (1/8) u + (8/3)*mean x (1/16) u

lemma triple_interp (i : Site n) (f : Heights n) :
    tripleRead (coord i) (interp f) = f i := by
  have h (r : ℝ) : IntervalIntegrable (fun θ => interp f (pt (coord i) r θ)) volume
      (-Real.pi) Real.pi := by
    refine Continuous.intervalIntegrable ?_ _ _
    unfold interp tri pt
    fun_prop
  have H : (∫ θ in -Real.pi..Real.pi, interp f (pt (coord i) (1/4) θ) / 3 -
      2*interp f (pt (coord i) (1/8) θ) + (8/3)*interp f (pt (coord i) (1/16) θ)) =
      (∫ _θ in -Real.pi..Real.pi, f i) := by simp_rw [interp_three]
  rw [intervalIntegral.integral_add (((h _).div_const 3).sub ((h _).const_mul 2))
      ((h _).const_mul _),intervalIntegral.integral_sub ((h _).div_const 3) ((h _).const_mul 2),
      intervalIntegral.integral_div,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      ←mean_eq,←mean_eq,←mean_eq,intervalIntegral.integral_const,smul_eq_mul] at H
  apply mul_left_cancel₀ (show 2*Real.pi ≠ 0 by positivity)
  unfold tripleRead
  linarith

lemma mean_converges (x : Plane) (r : ℝ) {u : ℕ → Test} {C : ℝ}
    {g : Plane → ℝ} (hc : ∀ m y, |(u m).1 y| ≤ C)
    (ht : ∀ y,Tendsto (fun m => (u m).1 y) atTop (𝓝 (g y))) :
    Tendsto (fun m => mean x r (u m).1) atTop (𝓝 (mean x r g)) := by
  have hw : Tendsto (fun m => ∫ θ in -Real.pi..Real.pi, (u m).1 (pt x r θ)) atTop
      (𝓝 (∫ θ in -Real.pi..Real.pi, g (pt x r θ))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · exact Eventually.of_forall fun m => ((u m).2.1.continuous.comp
        (show Continuous (pt x r) by unfold pt; fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall fun m => Filter.Eventually.of_forall fun θ _ =>
        (Real.norm_eq_abs _).trans_le (hc m _)
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun θ _ => ht _
  simp_rw [←mean_eq] at hw
  have h := hw.const_mul (2*Real.pi)⁻¹
  simpa only [←mul_assoc,inv_mul_cancel₀ (show 2*Real.pi ≠ 0 by positivity),one_mul] using h

end Debye.Grid
