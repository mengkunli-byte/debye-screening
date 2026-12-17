import DBUvVariance
import DBCircleStep
import Mathlib.MeasureTheory.Integral.Pi
/-! Sharp ultraviolet majorants, including non-neutral sources and repeated circles. -/
open Filter Topology MeasureTheory Real Finset
noncomputable section
namespace Debye
namespace Grid
variable {n k : ℕ}

lemma angle_sum (s : Fin k → Bool) (hn : (∑ i, charge (s i)) ≠ 0) :
    angleChar (∑ i, charge (s i)) = 0 := by
  let z : ℤ := ∑ i, if s i then 1 else -1
  have he : (z:ℝ) = (∑ i, charge (s i)) := by
    simp only [z,Int.cast_sum,charge]
    apply sum_congr rfl
    intro i _
    split <;> norm_num
  have hz : z ≠ 0 := by
    intro h; apply hn; rw [← he,h,Int.cast_zero]
  rw [← he,angleChar_nonzero hz]

lemma total_source (s : Fin k → Bool) (x : Fin k → Site n) (o : Plane) (a : ℝ) :
    (∑ i, arraySource o a (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 s x i) =
      ∑ i, charge (s i) := by
  simpa only [mul_one,univ_eq_empty,sum_empty,zero_add] using
    source_read o a (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 s x (fun _ => 1)

end Grid

open Grid Onsager
namespace Shell

theorem bare_N {n : ℕ} (p : Site n) (o : Plane) (bK : ℝ) {a c q d : ℝ}
    (hd : 0 < d) (hq : 0 < q) (ha : 0 < a) (hc : 0 < c) (hs : c ≤ n*a) :
    BareMajorant (((anchor p d).law.prod angleLaw).map readFree) o a d bK (walls q) (kernel q)
      (exp (bK/2)*baseCost d c (margin d)) (d/q) := by
  intro k s x
  rw [charArray_free p d hd,total_source]
  by_cases hn : (∑ i, Grid.charge (s i)) = 0
  · rw [hn, angleChar_zero, mul_one, Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),
      amplitude,mul_pow,mul_pow,mul_assoc,mul_assoc]
    let u := arraySource o a (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 s x
    have hv := variational s x o a d hd .N
    have ht : 2*(d*lengthSum x-margin d*k) ≤ (anchor p d).dualVar (sourceN u) := by
      apply hv.trans
      apply (anchor_lub p d hd u).1
      refine ⟨(2*d) • together s x,?_⟩
      simp only [u,centered, mul_sub,sum_sub_distrib,← sum_mul,total_source,hn,zero_mul,sub_zero]
    exact mul_le_mul_of_nonneg_left (variance_to_arrows x hd hq ha hc hs ht) (by positivity)
  · rw [angle_sum s hn,mul_zero,norm_zero,mul_zero]
    have hp : 0 ≤ majorant (walls q) (kernel q) x := by
      unfold majorant
      apply prod_nonneg
      intro i _
      apply sum_nonneg
      intro j _
      unfold arrow
      split
      · exact zero_le_one.trans (wall_ge _ _)
      · exact kernel_nonneg _ _ _
    unfold baseCost
    positivity
end Shell

def circleKernel {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → Probe → ℝ) (d ε : ℝ) {k : ℕ} (s : Fin k → Bool) (y : Fin k → Plane) :=
  (ε^(-d))^k • ∫ ω, phase (∑ i, charge (s i)*X ω (.circle (y i) ε)) ∂μ

namespace Contour
open Shell
variable {n k : ℕ} {Q : Square} {ε a d q v : ℝ} {x : Fin k → Site n}
  {y : Fin k → Plane} {b : Wall}

lemma angle (he : 0 < ε) (hc : ∀ i, y i ∈ Q.core ε) (s : Fin k → Bool) :
    angleFactor b Q (probes y ε) (fun i => Grid.charge (s i)) =
      if b = .D then 1 else angleChar (∑ i, Grid.charge (s i)) := by
  have hh (i : Fin k) : (probes y ε i).read Q 1 = 1 := by
    rw [probes,Probe.read,ite_eq_left ⟨he,hc i⟩]
    exact Real.circleAverage_const 1 _ _
  simp only [angleFactor,hh,mul_one]
  rfl

lemma positive_major (x : Fin k → Site n) (q : ℝ) : 0 ≤ majorant (walls q) (kernel q) x := by
  unfold majorant
  apply prod_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  unfold arrow
  split
  · exact zero_le_one.trans (wall_ge _ _)
  · exact kernel_nonneg _ _ _

theorem circle_bound_all {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Probe → ℝ} (hg : GaussianBox b Q d μ X)
    (s : Fin k → Bool) (h : Scale Q ε a n)
    (hy : ∀ i, y i ∈ cell Q.center a (x i)) (hc : ∀ i, y i ∈ Q.core ε)
    (hd : 0 < d) (hq : 0 < q) :
    ‖circleKernel μ X d ε s y‖ ≤ baseCost d Q.radius (loss d) ^ k *
      (majorant (walls q) (kernel q) x)^(d/q) := by
  obtain ⟨v,hv,ht⟩ := hg.2.2.2 _ (probes y ε) (fun i => Grid.charge (s i))
  rw [angle h.pos hc s] at ht
  simp only [probes] at ht
  rw [circleKernel,norm_smul,Real.norm_eq_abs,abs_of_pos
    (pow_pos (Real.rpow_pos_of_pos h.pos _) k),ht]
  by_cases hn : b = .D ∨ (∑ i, Grid.charge (s i)) = 0
  · have hp : (if b = .D then (1:ℂ) else angleChar (∑ i, Grid.charge (s i))) = 1 := by
      rcases hn with hn|hn <;> simp [hn]
    rw [hp,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact variance_to_arrows x hd hq h.pos Q.pos h.lower (variance s h hy hc hd hn hv)
  · rw [ite_eq_right (fun he => hn (Or.inl he)),
      angle_sum s (fun he => hn (Or.inr he)), mul_zero, norm_zero, mul_zero]
    have hp := positive_major x q
    have hr := Q.pos
    unfold baseCost
    positivity
end Contour
end Debye
