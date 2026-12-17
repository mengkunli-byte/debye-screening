import DBPhaseShells
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory

/-! # Two-scale covariance of the observed estimator
This module integrates against actual centred finite Gaussian increments
and independent, finitely-supported position and short-step jitter laws. -/
noncomputable section
namespace Debye.Recovery

variable {I J : Type*} [Fintype I] [Fintype J]
variable {α E W B r h : ℝ} {p : I → ℝ} {q : J → ℝ}

def pairConst (α E W B : ℝ) :=
  (2 * envelopeConst α E * W) *
  (remote (4*α+3*E) + 2 * cap α E + 2 * envelopeConst α E * B)

lemma pairConst_nonneg (ha : 0 ≤ α) (ht : α < 2) (he : 0 ≤ E)
    (hW : 0 ≤ W) (hB : 0 ≤ B) :
    0 ≤ pairConst α E W B := by
  have hd := remote_nonneg (show 0 ≤ 4*α+3*E by positivity)
  have hc := envelopeConst_pos ht E
  have hb : 0 ≤ cap α E := by unfold cap; positivity
  unfold pairConst
  positivity

lemma integrate_spike_pair
    {x z : I → ℝ} {y t : I → J → ℝ} (α E : ℝ) {K : I → J → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (h₁ : ∑ j, q j = 1)
    (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i)
    (hy : ∀ i j, 0 < y i j) (hk : ∀ i j, 0 < t i j)
    (ha : 0 ≤ α) (ht : α < 2) (he : 0 ≤ E)
    (hW : 0 ≤ W) (hB : 0 ≤ B) (hr : 0 < r)
    (bx : SmallBall univ p x W) (bz : SmallBall univ p z W)
    (by' : ∀ i, SmallBall univ q (y i) (B/r^2))
    (bt : ∀ i, SmallBall univ q (t i) (B/r^2))
    (hK : ∀ i j, |K i j| ≤
      (spike α E r (x i) + spike α E r (z i)) *
      (remote (4*α+3*E) + 2*cap α E + spike α E r (y i j) + spike α E r (t i j))) :
    |∑ i, p i * ∑ j, q j * K i j| ≤ pairConst α E W B * r^2 := by
  let C := remote (4*α+3*E) + 2*cap α E
  let M := C + 2 * envelopeConst α E * B
  have hM : 0 ≤ M := by
    have hd := remote_nonneg (show 0 ≤ 4*α+3*E by positivity)
    have hc := envelopeConst_pos ht E
    have hb : 0 ≤ cap α E := by unfold cap; positivity
    unfold M C
    positivity
  let f := spike α E r
  have hq₀ : 0 ≤ B/r^2 := by positivity
  have hstep (i : I) :
      |∑ j, q j * K i j| ≤ (f (x i) + f (z i)) * M := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h' (j : J) : |q j * K i j| ≤
        (f (x i)+f (z i)) * (q j*C + q j*f (y i j) + q j*f (t i j)) := by
      rw [abs_mul, abs_of_nonneg (hq j)]
      refine (mul_le_mul_of_nonneg_left (hK i j) (hq j)).trans ?_
      unfold f C
      apply le_of_eq; ring
    refine (sum_le_sum (fun j _ => h' j)).trans ?_
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, h₁, one_mul]
    refine mul_le_mul_of_nonneg_left ?_
      (add_nonneg (spike_nonneg α E hr (hx i)) (spike_nonneg α E hr (hz i)))
    have ht₁ := spike_total (E:=E) (fun j _ => hq j) (fun j _ => hy i j)
      hq₀ (by' i) hr ha ht
    have ht₂ := spike_total (E:=E) (fun j _ => hq j) (fun j _ => hk i j)
      hq₀ (bt i) hr ha ht
    refine (add_le_add (add_le_add le_rfl ht₁) ht₂).trans ?_
    unfold M
    apply le_of_eq
    field_simp
    ring
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h' (i : I) : |p i * ∑ j, q j * K i j| ≤ (p i*f (x i)+p i*f (z i))*M := by
    rw [abs_mul, abs_of_nonneg (hp i)]
    refine (mul_le_mul_of_nonneg_left (hstep i) (hp i)).trans ?_
    apply le_of_eq; ring
  refine (sum_le_sum (fun i _ => h' i)).trans ?_
  rw [← sum_mul, sum_add_distrib]
  have hx₁ := spike_total (E:=E) (fun i _ => hp i) (fun i _ => hx i) hW bx hr ha ht
  have hz₁ := spike_total (E:=E) (fun i _ => hp i) (fun i _ => hz i) hW bz hr ha ht
  refine (mul_le_mul_of_nonneg_right (add_le_add hx₁ hz₁) hM).trans ?_
  unfold M C pairConst
  apply le_of_eq; ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [IsGaussian μ]

/-- One covariance entry of the two averaged walks. No lower separation
of any endpoint is assumed. The cutoff applies also at coincidence. -/
theorem residual_bilinear
    {x z u v : I → ℝ} {y t a b : I → J → ℝ}
    (X : I → StrongDual ℝ V) (Y : I → J → StrongDual ℝ V)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (h₁ : ∑ j, q j = 1)
    (ha : 0 ≤ α) (ht : α < 2) (he : 0 ≤ E)
    (hW : 0 ≤ W) (hB : 0 ≤ B) (hh : 0 < h) (hr : h ≤ r)
    (bx : SmallBall univ p x W) (bz : SmallBall univ p z W)
    (by' : ∀ i, SmallBall univ q (y i) (B/r^2))
    (bt : ∀ i, SmallBall univ q (t i) (B/r^2))
    (cx : ∀ i, Potential α E h (x i) (u i))
    (cz : ∀ i, Potential α E h (z i) (v i))
    (cy : ∀ i j, Potential α E h (y i j) (a i j))
    (ct : ∀ i j, Potential α E h (t i j) (b i j))
    (xy : ∀ i j, |x i - y i j| ≤ 2*r)
    (zt : ∀ i j, |z i - t i j| ≤ 2*r)
    (hX : ∀ i, (∫ f, X i f ∂μ) = 0)
    (hY : ∀ i j, (∫ f, Y i j f ∂μ) = 0)
    (hcov : ∀ i j, cov[⇑(X i), ⇑(Y i j); μ] = u i - a i j - (v i - b i j)) :
    |∑ i, p i * ∑ j, q j * (∫ f, residual μ (X i) f * residual μ (Y i j) f ∂μ)| ≤
      pairConst α E W B * r^2 := by
  refine integrate_spike_pair α E hp hq h₁ (fun i => hh.trans_le (cx i).cutoff)
    (fun i => hh.trans_le (cz i).cutoff) (fun i j => hh.trans_le (cy i j).cutoff)
    (fun i j => hh.trans_le (ct i j).cutoff) ha ht he hW hB (hh.trans_le hr)
    bx bz by' bt (fun i j => ?_)
  rw [residual_cross (hX i) (hY i j), hcov i j]
  exact pair_bound (cx i) (cy i j) (cz i) (ct i j) hh ha he hr (xy i j) (zt i j)

end Debye.Recovery
