import DBNeumannRisk
import DBGridL2
import DBPhaseControl
import DBRiemann

/-! Removing the sampled constant mode costs a vanishing deterministic term
on continuum-neutral probes. There is no approximation to a free law by a
grounded law in this argument. -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.Grid
variable {n : ℕ} {d z bK C : ℝ}

lemma centered_zero [NeZero n] (u : Heights n) : (∑ i,centered u i) = 0 := by
  have hp : (Fintype.card (Site n) : ℝ) ≠ 0 := by positivity
  simp only [centered,averageH,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    mul_div_cancel₀ _ hp,sub_self]

lemma centered_sq [NeZero n] (u : Heights n) :
    (∑ i,(centered u i)^2) ≤ ∑ i,(u i)^2 := by
  have hz := centered_zero u
  have h := sum_nonneg (s := (univ : Finset (Site n)))
    (fun _ _ => sq_nonneg (averageH u))
  calc
    _ ≤ (∑ i,(centered u i)^2) + (∑ _ : Site n, (averageH u)^2) +
        2 * averageH u * ∑ i, centered u i := by rw [hz,mul_zero,add_zero];exact le_add_of_nonneg_right h
    _ ≤ _ := by
      rw [←sum_add_distrib,mul_sum,←sum_add_distrib]
      apply sum_le_sum
      intro i _
      unfold centered
      nlinarith [sq_nonneg (averageH u - u i)]

lemma averageH_free [NeZero n] (x : Heights n × ℝ) : averageH (readFree x) = x.2 := by
  have hp : (Fintype.card (Site n) : ℝ) ≠ 0 := by positivity
  rw [averageH]
  simp only [readFree,sum_add_distrib,centered_zero,sum_const,card_univ,nsmul_eq_mul,
    zero_add,mul_div_cancel_left₀ _ hp]

lemma free_mean [NeZero n] (p : Site n) (d A : ℝ) :
    ∀ᵐ x ∂freeLaw p d A, |averageH x| ≤ 2 * Real.pi := by
  have ha : ∀ᵐ t ∂angleLaw, |t| ≤ 2 * Real.pi := by
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (abs_of_pos ht.1).trans_le ht.2
  have hq : ∀ᵐ x ∂(anchor p d).law.prod angleLaw, |x.2| ≤ 2 * Real.pi :=
    Measure.quasiMeasurePreserving_snd.ae ha
  refine Eventually.filter_mono (tilted_absolutelyContinuous (quotientBare p d) _).ae_le ?_
  have hu : Continuous (readFree (n:=n)) := by unfold readFree centered averageH; fun_prop
  rw [quotientBare, ae_map_iff hu.aemeasurable
    (measurableSet_le ((show Continuous (averageH (n:=n)) by unfold averageH;fun_prop).abs.measurable)
      measurable_const)]
  simpa only [averageH_free] using hq

lemma free_decomp (x u : Heights n) :
    (∑ i, x i * u i) = fieldSum (centered u) x + averageH x * ∑ i,u i := by
  simp only [fieldSum,centered,averageH,sub_mul,sum_sub_distrib,←mul_sum]
  rw [sum_congr (s₁:=univ) rfl (fun i _ => mul_comm (x i) (u i))]
  ring

lemma scaled_free [NeZero n] (p : Site n) (hd : 0 < d) (A : ℝ) (u : Heights n)
    (a : ℝ) (o : Plane) (f : Test) (hu : ∀ i,u i = f.1 (location o a i)) (bK : ℝ) :
    (∫ x, deficit f x ∂(freeLaw p d A).map (sample o a d bK)) ≤
      2 * (a^2)^2 * (∫ x,(fieldSum (centered u) x)^2 ∂freeLaw p d A) +
        2*(2*Real.pi)^2*(a^2 * ∑ i,u i)^2 := by
  have := freeLaw_prob p hd A
  have hm := (sample_measurable (n:=n) o a d bK).aemeasurable (μ := freeLaw p d A)
  have := (Measure.isProbabilityMeasure_map_iff hm).mpr ‹_›
  have hi := freeLaw_integrable p hd A (centered u) (centered_zero _)
  have hj : Integrable (fun x => (fieldSum (centered u) x)^2) (freeLaw p d A) := by
    simpa only [fieldSum,mul_comm] using hi
  have hr := (deficit_int (μ:=(freeLaw p d A).map (sample o a d bK)) f)
  rw [integral_map hm hr.aestronglyMeasurable]
  set c := 2*(2*Real.pi)^2*(a^2 * ∑ i,u i)^2
  have hk := (hj.const_mul (2 * (a^2)^2)).add (integrable_const c)
  refine le_trans (integral_mono_ae ((integrable_map_measure hr.aestronglyMeasurable hm).mp hr)
    hk ?_) ?_
  · filter_upwards [free_mean p d A] with x hx
    refine le_trans (deficit_bound f (sample o a d bK x)) ?_
    change (a^2 * ∑ i,x i * f.1 (location o a i))^2 ≤
      2 * (a^2)^2 * (fieldSum (centered u) x)^2 + c
    simp_rw [←hu]
    rw [free_decomp]
    have hs : (averageH x)^2 ≤ (2*Real.pi)^2 := by nlinarith [sq_abs (averageH x), abs_nonneg (averageH x)]
    unfold c
    have hh := mul_le_mul_of_nonneg_right hs (sq_nonneg (a^2 * ∑ i,u i))
    nlinarith only [hh, sq_nonneg (a^2*(fieldSum (centered u) x - averageH x * ∑ i,u i))]
  · simp only [Pi.add_apply]
    rw [integral_add (hj.const_mul _) (integrable_const c),integral_const_mul]
    simp

lemma joint_deficit {v : ℕ → Law} {μ : Law} (h : JointAlong atTop v μ .N)
    (f : Test) (hf : neutral f) :
    Tendsto (fun N => ∫ a, deficit f a ∂v N) atTop (𝓝 (∫ a,deficit f a ∂μ)) := by
  refine h 1 0 (fun _ => f) Fin.elim0 (.inr (fun _ => hf))
    (fun x => ‖phase (x.1 0) - 1‖^2) (by unfold phase; fun_prop) ⟨4,fun x => ?_⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  have u := norm_sub_le (phase (x.1 0)) 1
  rw [phase_norm, norm_one] at u
  nlinarith [norm_nonneg (phase (x.1 0) - 1)]

theorem NeutralChi.control {v : Square → Law} (h : NeutralChi d z bK C)
    (hd : 0 < d) (hc : 0 < C)
    (hv : ∀ q, JointAlong atTop (neumann d z bK q) (v q) .N) :
    PhaseControl .N v (2*C) := by
  intro f hne ε hε
  have hf := hne.resolve_left (by decide)
  obtain ⟨δ,hδ,he⟩ := center_sum f (ε/(4*C)) (by positivity)
  filter_upwards [Square.large 1,Square.eventual_cover f.2.2] with q hq hs
  have hmin : 1 ≤ q.radius := by
    unfold Square.clearance at hq
    linarith [norm_nonneg q.center]
  have hs₀ : (∫ x in q.inside, f.1 x) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => image_eq_zero_of_notMem_tsupport (mt (@hs y) hy))]
    exact hf
  have hsmall := scalar_sum q f.2.1.continuous
  rw [hs₀] at hsmall
  have hb := (hsmall.pow 2).const_mul (2*(2*Real.pi)^2)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hb
  apply le_of_tendsto (joint_deficit (hv q) f hf)
  filter_upwards [h, mesh_zero.eventually (gt_mem_nhds hδ),eventually_gt_atTop 0,
    hb.eventually (gt_mem_nhds (half_pos hε))] with N hN ht hpos hsmall'
  have hp : 0 < (N:ℝ) := by positivity
  have ha : 0 < mesh N := inv_pos.mpr hp
  let _ : NeZero (order q N) := ⟨by unfold order; omega⟩
  let u (i : Site (order q N)) := f.1 (location q.center (mesh N) i)
  have hn : N ≤ order q N := by
    have hl := Nat.le_floor (show (N:ℝ) ≤ q.radius * N by nlinarith)
    unfold order
    omega
  have hχ := hN _ hn (seed q N) (centered u) (centered_zero _)
  refine (scaled_free _ hd _ u (mesh N) q.center f (fun _ => rfl) bK).trans ?_
  have hmain := (mul_le_mul_of_nonneg_left
    (hχ.trans (mul_le_mul_of_nonneg_left (centered_sq u) (by positivity)))
    (show 0 ≤ 2 * (mesh N^2)^2 by positivity))
  have hcost : 2 * (mesh N^2)^2 * (C*N^2 * ∑ i,(u i)^2) ≤ 2*C * f.mass + ε/2 := by
    calc
      _ = 2*C * (mesh N^2 * ∑ i,(u i)^2) := by unfold mesh;field_simp
      _ ≤ 2*C * (f.mass + ε/(4*C)) := mul_le_mul_of_nonneg_left (he _ ha ht _ _) (by positivity)
      _ = _ := by field_simp; ring
  exact (add_le_add (hmain.trans hcost) (le_of_lt hsmall')).trans (by linarith)

end Debye.Grid
