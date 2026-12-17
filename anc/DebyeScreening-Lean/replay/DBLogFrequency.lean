import DBLogShift

/-! Variances of circle differences, including a free real frequency.
The common uniform angle cancels on every wall. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.Radial

variable {x y : Plane} {a b r d : ℝ} {q : Square} {w : Wall} {s t : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}

def corr (μ : Measure Ω) (X : Ω → Probe → ℝ) (t : ℝ) (a b : ℝ) (x y : Plane) :=
  ∫ ω, phase (t * (X ω (.circle x a) - X ω (.circle y b))) ∂μ

lemma read_mean (ha : 0 < a) (hx : x ∈ q.core a) (u : Test) :
    (Probe.circle x a).read q (centerProbe w q u) =
      mean x a u.1 - if w = .D then 0 else ⨍ y in q.inside, u.1 y := by
  rw [Probe.read,ite_eq_left (And.intro ha hx)]
  by_cases h : w=.D
  · rw [centerProbe,ite_eq_left h,ite_eq_left h,sub_zero]
    rfl
  rw [centerProbe,ite_eq_right h,ite_eq_right h]
  exact (avg_sub x ha.le u.2.1.continuous continuous_const).trans
    (congrArg (_ - ·) (avg_const x a _))

lemma contrast_variance (hg : GaussianBox w q d μ X)
    (ha : 0 < a) (hb : 0 < b) (hx : x ∈ q.core a) (hy : y ∈ q.core b) (t : ℝ) :
    ∃ v, IsLUB (variational w q d (fun u => t * contrast x y a b u)) v ∧
      corr μ X t a b x y = (Real.exp (-v/2) : ℂ) := by
  let p : Fin 2 → Probe := ![.circle x a, .circle y b]
  let c : Fin 2 → ℝ := ![t,-t]
  obtain ⟨v,hv,h⟩ := hg.2.2.2 2 p c
  have hp (u : Test) : (∑ i, c i * (p i).read q (centerProbe w q u)) =
      t * contrast x y a b u := by
    simp only [Fin.sum_univ_two,p,c,Matrix.cons_val_zero,Matrix.cons_val_one,
      read_mean ha hx u,read_mean hb hy u,contrast]
    ring
  refine ⟨v,?_,?_⟩
  · simpa only [variational,gaussianEnergySet,hp] using hv
  · have hp1 : (∑ i, c i * (p i).read q 1) = 0 := by
      simp [Fin.sum_univ_two,p,c,Probe.read,ha,hb,hx,hy,Real.circleAverage_const]
    have hc : angleFactor w q p c = 1 := by
      unfold angleFactor
      split
      · rfl
      simp only [hp1,mul_zero,phase,Complex.ofReal_zero,Complex.exp_zero,
        intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀
          (show 2*Real.pi ≠ 0 by positivity),one_smul]
    rw [hc,mul_one] at h
    have hl (ω : Ω) : (∑ i, c i * X ω (p i)) =
        t * (X ω (.circle x a) - X ω (.circle y b)) := by
      simp [Fin.sum_univ_two,c,p,sub_eq_add_neg,mul_add]
    simpa only [corr,hl] using h

lemma scale_mean (x : Plane) (a : ℝ) (u : Test) (t : ℝ) :
    mean x a (u.scale t).1 = t * mean x a u.1 :=
  Real.circleAverage_fun_smul (𝕜:=ℝ) (E:=ℝ) (a:=t) (f:=fun z : ℂ => u.1 (z.re,z.im))

lemma scale_contrast (x y : Plane) (a b : ℝ) (u : Test) (t : ℝ) :
    contrast x y a b (u.scale t) = t * contrast x y a b u := by
  rw [contrast,contrast,scale_mean,scale_mean,mul_sub]

lemma scale_E (d : ℝ) (S : Set Plane) (u : Test) (t : ℝ) :
    energy d S (u.scale t) = t^2 * energy d S u := by
  have ht (y e : Plane) : fderiv ℝ (u.scale t).1 y e = t * fderiv ℝ u.1 y e :=
    u.dir_scale t e y
  unfold energy
  simp only [ht,mul_pow,← mul_add]
  rw [integral_const_mul]
  ring

lemma scaled_lub_le {v v' : ℝ} (t : ℝ) (ht : t ≠ 0)
    (hv : IsLUB (variational w q d (contrast x y a b)) v)
    (hv' : IsLUB (variational w q d (fun u => t * contrast x y a b u)) v') :
    v' = t^2 * v := by
  apply le_antisymm
  · refine hv'.2 ?_
    rintro _ ⟨u,hu,rfl⟩
    have h := hv.1 (show 2*contrast x y a b (u.scale t⁻¹) -
        energy d (energyRegion w q) (u.scale t⁻¹) ∈ _ from
      ⟨_, fun h => (u.ts_scale _).trans (hu h),rfl⟩)
    rw [scale_contrast,scale_E] at h
    convert mul_le_mul_of_nonneg_left h (sq_nonneg t) using 1
    field_simp
  · rw [mul_comm,← le_div_iff₀ (sq_pos_of_ne_zero ht)]
    refine hv.2 ?_
    rintro _ ⟨u,hu,rfl⟩
    have h := hv'.1 (show 2*(t*contrast x y a b (u.scale t)) -
        energy d (energyRegion w q) (u.scale t) ∈ _ from
      ⟨_,fun h => (u.ts_scale _).trans (hu h),rfl⟩)
    rw [scale_contrast,scale_E] at h
    rw [le_div_iff₀ (sq_pos_of_ne_zero ht)]
    linarith only [h]

lemma corr_main (hg : GaussianBox w q d μ X)
    (ha : 0 < a) (hb : 0 < b) (hx : x ∈ q.core a) (hy : y ∈ q.core b) :
    ∃ v, IsLUB (variational w q d (contrast x y a b)) v ∧
      ∀ t : ℝ, t ≠ 0 → corr μ X t a b x y = (Real.exp (-(t^2*v)/2) : ℂ) := by
  obtain ⟨v,hv,_⟩ := contrast_variance hg ha hb hx hy 1
  simp only [one_mul] at hv
  refine ⟨v,hv,fun t ht => ?_⟩
  obtain ⟨v',hv',h⟩ := contrast_variance hg ha hb hx hy t
  rw [h,scaled_lub_le t ht hv hv']

end Debye.Radial
