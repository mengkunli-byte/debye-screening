import DBGibbsGreen
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Massless free finite-volume reference field
The auxiliary Gaussian pin is removed by centering, and the *same* Haar angle
is added at all sites. Only the neutral part enters the dual Green energy. -/

open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.Grid

def angleLaw : Measure ℝ :=
  (ENNReal.ofReal (2*Real.pi))⁻¹ • volume.restrict (Set.Ioc (0:ℝ) (2*Real.pi))

instance : IsProbabilityMeasure angleLaw := by
  constructor
  rw [angleLaw, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ioc, sub_zero, smul_eq_mul,
    ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]

def angleChar (r : ℝ) := (2 * Real.pi : ℝ)⁻¹ • ∫ θ in (0:ℝ)..2*Real.pi, phase (θ*r)

lemma integral_angle (r : ℝ) :
    (∫ θ, phase (θ*r) ∂angleLaw) = angleChar r := by
  rw [angleLaw, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
    angleChar, intervalIntegral.integral_of_le (by positivity)]

@[simp] theorem angleChar_zero : angleChar 0 = 1 := by
  rw [← integral_angle]
  simp [phase]

theorem angleChar_nonzero {z : ℤ} (hz : z ≠ 0) : angleChar z = 0 := by
  have hh : Complex.I * (z : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hz)
  have he (θ : ℝ) : phase (θ*z) = Complex.exp (Complex.I * (z:ℂ) * θ) := by
    unfold phase
    push_cast
    congr 1
    ring
  simp_rw [angleChar, he]
  rw [integral_exp_mul_complex hh,
    show Complex.I * (z : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        (z : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]
  simp

lemma angle_small {s : ℝ} (hs : 0 < s) : 0 < angleLaw.real (Metric.ball (0:ℝ) s) := by
  have hp : 0 < min (s/2) (2*Real.pi) := lt_min (by linarith) (by positivity)
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  apply ne_of_gt
  rw [angleLaw, Measure.smul_apply, Measure.restrict_apply measurableSet_ball, smul_eq_mul]
  apply ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
  apply ne_of_gt
  have ht : Set.Ioc (0:ℝ) (min (s/2) (2*Real.pi)) ⊆
      Metric.ball (0:ℝ) s ∩ Set.Ioc 0 (2*Real.pi) := by
    rintro y ⟨hy,hy'⟩
    obtain ⟨h1,h2⟩ := le_min_iff.mp hy'
    exact ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy]; linarith, hy, h2⟩
  exact lt_of_lt_of_le (by rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_pos.mpr hp)
    (measure_mono ht)

variable {n : ℕ} (p : Site n) (d : ℝ)

def anchor : RealBox (Site n) := {box n d 0 0 .N with mass := fun i => if i=p then 1 else 0}

lemma anchored (hd : 0 < d) : (anchor p d).Grounded := by
  have hk : 0 < stiffness d := by unfold stiffness; positivity
  refine ⟨hk, fun i => by simp [anchor]; split <;> norm_num, ?_⟩
  intro S hs hh
  obtain ⟨q,hq⟩ := hs
  have first (j : Fin n) (u v : Fin n) : (u,j) ∈ S ↔ (v,j) ∈ S := by
    have h (r t : Fin n) (hrt : r.val ≤ t.val) : (r,j) ∈ S ↔ (t,j) ∈ S := by
      suffices h' : ∀ k : ℕ, ∀ i : Fin n, i.val + k = t.val → ((i,j) ∈ S ↔ (t,j) ∈ S) by
        exact h' (t.val - r.val) r (by omega)
      intro k
      induction k with
      | zero =>
        intro i hi
        rw [show i = t by ext; omega]
      | succ k ih =>
        intro i hi
        let l : Fin n := ⟨i.val+1, by omega⟩
        exact (hh ((i,j),(l,j)) ((mem_bonds _).2 (Or.inl ⟨rfl,rfl⟩))).trans
          (ih l (by dsimp [l]; omega))
    rcases le_total u.val v.val with hu|hu
    · exact h u v hu
    · exact (h v u hu).symm
  have second (j : Fin n) (u v : Fin n) : (j,u) ∈ S ↔ (j,v) ∈ S := by
    have h (r t : Fin n) (hrt : r.val ≤ t.val) : (j,r) ∈ S ↔ (j,t) ∈ S := by
      suffices h' : ∀ k : ℕ, ∀ i : Fin n, i.val + k = t.val → ((j,i) ∈ S ↔ (j,t) ∈ S) by
        exact h' (t.val - r.val) r (by omega)
      intro k
      induction k with
      | zero =>
        intro i hi
        rw [show i = t by ext; omega]
      | succ k ih =>
        intro i hi
        let l : Fin n := ⟨i.val+1, by omega⟩
        exact (hh ((j,i),(j,l)) ((mem_bonds _).2 (Or.inr ⟨rfl,rfl⟩))).trans
          (ih l (by dsimp [l]; omega))
    rcases le_total u.val v.val with hu|hu
    · exact h u v hu
    · exact (h v u hu).symm
  exact ⟨p, (second p.1 q.2 p.2).mp ((first q.2 q.1 p.1).mp hq), by simp [anchor]⟩

lemma anchor_q (x : Heights n) :
    (anchor p d).q x = (box n d 0 0 .N).q x + (x p)^2 := by
  simp [RealBox.q, anchor, box, ite_mul, add_comm]

def averageH (x : Heights n) := (∑ i, x i) / (Fintype.card (Site n) : ℝ)

def centered (x : Heights n) : Heights n := fun i => x i - averageH x

lemma averageH_sub (x : Heights n) (c : ℝ) [NeZero n] :
    averageH (fun i => x i - c) = averageH x - c := by
  have hp : (Fintype.card (Site n) : ℝ) ≠ 0 := by positivity
  rw [averageH, averageH, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    sub_div, mul_div_cancel_left₀ _ hp]

lemma centered_sub (x : Heights n) (c : ℝ) [NeZero n] :
    centered (fun i => x i - c) = centered x := by
  funext i
  rw [centered, averageH_sub, centered]
  ring

lemma q_sub (x : Heights n) (c : ℝ) :
    (box n d 0 0 .N).q (fun i => x i - c) = (box n d 0 0 .N).q x := by
  simp [RealBox.q, box, sub_sub_sub_cancel_right]

def readFree (x : Heights n × ℝ) : Heights n := fun i => centered x.1 i + x.2

def sourceN (v : Heights n) : Module.Dual ℝ (Heights n) := RealBox.source (centered v)

lemma sourceN_apply (v x : Heights n) :
    sourceN v x = ∑ i, v i * centered x i := by
  simp only [sourceN, RealBox.source_apply, centered, averageH, sub_mul, mul_sub,
    sum_sub_distrib, ← mul_sum, ← sum_mul]
  ring

theorem anchor_lub (hd : 0 < d) (v : Heights n) :
    IsLUB {u | ∃ x : Heights n,
      u = 2*(∑ i, v i * centered x i) - (box n d 0 0 .N).q x}
      ((anchor p d).dualVar (sourceN v)) := by
  have hn : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le p.1.val |>.trans_lt p.1.isLt)⟩
  have h := (anchor p d).dualVar_isLUB (anchored p d hd) (sourceN v)
  constructor
  · rintro u ⟨x,rfl⟩
    exact h.1 ⟨fun i => x i - x p, by
      rw [sourceN_apply, centered_sub, anchor_q, q_sub]
      simp⟩
  · intro y hy
    apply h.2
    rintro z ⟨x,rfl⟩
    have ht := hy (show 2*(∑ i, v i * centered x i) - (box n d 0 0 .N).q x ∈
      {u | ∃ x : Heights n, u = 2*(∑ i, v i * centered x i) - (box n d 0 0 .N).q x}
      from ⟨x,rfl⟩)
    rw [sourceN_apply, anchor_q]
    linarith [sq_nonneg (x p)]

theorem anchor_independent (hd : 0 < d) (v : Heights n) (p' : Site n) :
    (anchor p d).dualVar (sourceN v) = (anchor p' d).dualVar (sourceN v) :=
  (anchor_lub p d hd v).unique (anchor_lub p' d hd v)

theorem free_characteristic (hd : 0 < d) (v : Heights n) :
    (∫ z, phase (∑ i, v i * readFree z i) ∂(anchor p d).law.prod angleLaw) =
       (Real.exp (-(anchor p d).dualVar (sourceN v)/2) : ℂ) * angleChar (∑ i, v i) := by
  have := (anchor p d).prob (anchored p d hd)
  have he (z : Heights n × ℝ) :
      phase (∑ i, v i * readFree z i) =
        phase (sourceN v z.1) * phase (z.2 * ∑ i, v i) := by
    rw [sourceN_apply]
    simp only [readFree, mul_add, sum_add_distrib, ← sum_mul,
      phase, Complex.ofReal_add, mul_comm (∑ i, v i) z.2, Complex.exp_add]
  simp_rw [he]
  rw [integral_prod_mul (μ := (anchor p d).law) (ν := angleLaw)
    (fun x => phase (sourceN v x)) (fun t => phase (t * ∑ i, v i)), integral_angle,
    RealBox.gaussian_characteristic _ (anchored p d hd) (fun _ => rfl)]

end Debye.Grid

