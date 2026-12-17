import DBSourceShift
import DBUvUniform

/-! Smooth reweighting after an imaginary Gaussian shift.  The marked tests
need not be continuous: continuity is used only for the inserted smooth field. -/
open MeasureTheory Filter Topology Set Finset
noncomputable section
namespace Debye
open Contour Grid

def liftWeight (f : Test) (s : Bool) (w : Weight) : Weight where
  toFun y := w y * (Real.exp (-charge s * f.1 y) : ℂ)
  bdd := by
    obtain ⟨B,hB⟩ := w.bdd
    obtain ⟨C,hC⟩ := f.2.2.exists_bound_of_continuous f.2.1.continuous
    refine ⟨B * Real.exp C,fun x => ?_⟩
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul (hB _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      ((norm_nonneg (w x)).trans (hB x))
    have := hC x
    rw [Real.norm_eq_abs] at this
    cases s <;> simp [charge] <;> linarith [abs_le.mp this]
  meas := w.meas.mul ((show Continuous (fun y => (Real.exp (-charge s * f.1 y) : ℂ)) by
    have := f.2.1.continuous;fun_prop).measurable)
  compact := HasCompactSupport.mul_right (f':=fun y => (Real.exp (-charge s * f.1 y) : ℂ)) w.compact

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}
  {Q : Square} {d : ℝ} {b : Wall} {f : Test} {k : ℕ}

def signal (s : Fin k → Bool) (u : Fin k → ℝ) : ℝ :=
  Real.exp (-(∑ i, charge (s i)*u i))

lemma markedWeight.lift (s : Fin k → Bool) (w : Fin k → Weight) (y : Fin k → Plane)
    (f : Test) :
    markedWeight s (fun i => liftWeight f (s i) (w i)) y =
      markedWeight s w y * (signal s (fun i => f.1 (y i)) : ℂ) := by
  have h (i : Fin k) : signed (liftWeight f (s i) (w i) (y i)) (s i) =
      signed (w i (y i)) (s i) * (Real.exp (-(charge (s i)*f.1 (y i))) : ℂ) := by
    rw [show liftWeight f (s i) (w i) (y i) = _ * (Real.exp (-charge (s i) * f.1 (y i)) : ℂ) from rfl,Grid.signed_mul,neg_mul]
    congr 1
    cases s i <;> simp only [signed,Bool.false_eq_true,ite_true,ite_false,Complex.star_def,Complex.conj_ofReal]
  simp only [markedWeight,h,prod_mul_distrib,signal,← sum_neg_distrib,Real.exp_sum,Complex.ofReal_prod]

lemma circle_near (Q : Square) (f : Test) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ y ∈ Q.core ε,
      dist ((Probe.circle y ε).read Q f.1) (f.1 y) < δ := by
  obtain ⟨r,hr,h⟩ := Metric.uniformContinuous_iff.mp
    (f.2.2.uniformContinuous_of_continuous f.2.1.continuous) (δ/2) (by positivity)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with ε he her y hy
  have hn (z : Plane) (hz : sep z y ≤ ε) := abs_lt.mp
    (show |f.1 z - f.1 y| < δ/2 by
      rw [←Real.dist_eq];exact h (((Radial.sep_ge z y).trans hz).trans_lt her))
  have h₁ := circle_bound f y he hy 1 (f.1 y - δ/2) (fun z hz => by linarith [hn z hz])
  have h₂ := circle_bound f y he hy (-1) (-f.1 y - δ/2) (fun z hz => by linarith [hn z hz])
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

lemma uniform_signal (Q : Square) (f : Test) (s : Fin k → Bool)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ y : Fin k → Plane, (∀ i, y i ∈ Q.core ε) →
      |signal s (fun i => (probes y ε i).read Q f.1) -
      signal s (fun i => f.1 (y i))| ≤ δ := by
  obtain ⟨C,hC⟩ := f.2.2.exists_bound_of_continuous f.2.1.continuous
  have h₀ := (norm_nonneg _).trans (hC 0)
  have hc : Continuous (signal s) := by unfold signal;fun_prop
  obtain ⟨r,hr,hr'⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:Fin k → ℝ) (C+1)).uniformContinuousOn_of_continuous hc.continuousOn) δ hδ
  filter_upwards [circle_near Q f (lt_min hr zero_lt_one)] with ε he y hy
  let u := fun i => (probes y ε i).read Q f.1
  let v := fun i => f.1 (y i)
  have huv : dist u v < min r 1 :=
    (dist_pi_lt_iff (lt_min hr zero_lt_one)).mpr fun i => he _ (hy i)
  have hv : dist v 0 ≤ C := by
    rw [dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg h₀).mpr fun i => hC _
  rw [← Real.dist_eq]
  exact (hr' (x:=u) (y:=v)
    (Metric.mem_closedBall.mpr ((dist_triangle u v 0).trans
      (by linarith [(lt_min_iff.mp huv).2]))) (Metric.mem_closedBall.mpr (by linarith))
      (lt_min_iff.mp huv).1).le
end Debye
