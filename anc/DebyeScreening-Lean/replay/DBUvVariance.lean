import DBUvGlue
/-! # A multipoint estimate for the genuine continuum variational energy
The charge-neutrality restriction is required only for the two free
boundary conditions, and only in the lower bound on the variance. -/
open Filter Topology MeasureTheory Real Finset
noncomputable section
namespace Debye.Contour
open Grid Shell Radial
variable {n k : ℕ} {Q : Square} {ε a d v : ℝ} {x : Fin k → Site n}
  {y : Fin k → Plane} {b : Wall}

def capCost := log_trial.choose

lemma cap_nonneg : 0 ≤ capCost := log_trial.choose_spec.1

lemma capacitor (h : Scale Q ε a n) (_hy : ∀ i, y i ∈ cell Q.center a (x i))
    (i : Fin k) : ∃ f : Test,
      (∀ z ∈ tsupport f.1, 1 < safe x i ∧ dist z (y i) < reach ε x i) ∧
      (∀ z, sep z (y i) ≤ ε → f.1 z ≥ log (safe x i) - capCost) ∧
      (∫ z, e2 f.1 z) ≤ 2*π*log (safe x i)+capCost := by
  by_cases hi : 1 < safe x i
  · obtain ⟨f,hf,hv,hb⟩ := log_trial.choose_spec.2 (y i) _ _ h.pos (reach_min h.pos x i)
    have hr : reach ε x i / ε = safe x i := mul_div_cancel_right₀ _ h.pos.ne'
    rw [hr] at hv hb
    exact ⟨f,fun z hz => ⟨hi, hf hz⟩,hv,hb⟩
  · have hs : safe x i = 1 := by have := safe_pos x i; omega
    refine ⟨⟨fun _ => 0,contDiff_const,HasCompactSupport.zero⟩,?_,?_,?_⟩
    · simp
    · intro z _
      simpa [hs] using cap_nonneg
    · simpa [hs,e2] using cap_nonneg

lemma circle_integrable (u : Test) (x : Plane) (ε : ℝ) :
    CircleIntegrable (fun z : ℂ => u.1 (z.re,z.im)) ⟨x.1,x.2⟩ ε :=
  (u.2.1.continuous.comp (Complex.continuous_re.prodMk Complex.continuous_im)).continuousOn.circleIntegrable'

lemma circle_bound (u : Test) (x : Plane) (he : 0 < ε) (hx : x ∈ Q.core ε)
    (c l : ℝ) (hl : ∀ z, sep z x ≤ ε → l ≤ c*u.1 z) :
    l ≤ c * Probe.read Q u.1 (.circle x ε) := by
  rw [Probe.read, ite_eq_left ⟨he,hx⟩]
  change l ≤ c • Real.circleAverage (fun z : ℂ => u.1 (z.re,z.im)) ⟨x.1,x.2⟩ ε
  rw [← Real.circleAverage_smul]
  apply (Real.circleAverage_const l ⟨x.1,x.2⟩ ε).symm.le.trans
  refine Real.circleAverage_mono (circleIntegrable_const _ _ _)
    ((circle_integrable u x ε).const_smul (a:=c)) ?_
  intro z hz
  rw [Metric.mem_sphere, abs_of_pos he] at hz
  apply hl
  rw [← hz,Complex.dist_eq,Complex.norm_def,Complex.normSq_apply]
  simp [sep,sq]

def probes (y : Fin k → Plane) (ε : ℝ) (i : Fin k) := Probe.circle (y i) ε

lemma center_cancel (u : Test) (s : Fin k → Bool) (he : 0 < ε)
    (hy : ∀ i, y i ∈ Q.core ε) (hn : b = .D ∨ (∑ i, Grid.charge (s i)) = 0) :
    (∑ i, Grid.charge (s i) * (probes y ε i).read Q (centerProbe b Q u)) =
      ∑ i, Grid.charge (s i) * (probes y ε i).read Q u.1 := by
  by_cases hb : b = .D
  · simp only [centerProbe,ite_eq_left hb]
  have hx (i : Fin k) :
      (probes y ε i).read Q (centerProbe b Q u) =
        (probes y ε i).read Q u.1 - ⨍ z in Q.inside, u.1 z := by
    simp only [probes, Probe.read, ite_eq_left (And.intro he (hy i)),centerProbe,ite_eq_right hb]
    exact (Real.circleAverage_sub (circle_integrable u (y i) ε)
      (circleIntegrable_const (⨍ z in Q.inside, u.1 z) _ _)).trans
        (congrArg (_ - ·) (Real.circleAverage_const _ _ _))
  simp_rw [hx,mul_sub,sum_sub_distrib,← sum_mul,hn.resolve_left hb,zero_mul,sub_zero]

def loss (d : ℝ) := 2*d*capCost+(2*d)^2*stiffness d * capCost/2

theorem variance (s : Fin k → Bool) (h : Scale Q ε a n)
    (hy : ∀ i, y i ∈ cell Q.center a (x i)) (hc : ∀ i, y i ∈ Q.core ε)
    (hd : 0 < d) (hn : b = .D ∨ (∑ i, Grid.charge (s i)) = 0)
    (hv : IsLUB (gaussianEnergySet b Q d (probes y ε) (fun i => Grid.charge (s i))) v) :
    2*(d*lengthSum x - loss d*k) ≤ v := by
  choose u hu hr he using capacitor h hy
  let c := fun i => 2*d*Grid.charge (s i)
  let f := comb c u
  have ha : allowed b Q f := by
    intro _ z hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (comb_support c u hz)
    exact reach_inside h hy (hu _ _ hi).1 (hu _ _ hi).2
  have disj (i j : Fin k) (z : Plane)
      (hz : z ∈ tsupport (u i).1) (hz' : z ∈ tsupport (u j).1) : i = j := by
    by_contra hij
    obtain ⟨hi,hi'⟩ := hu _ _ hz
    have ht := (hu _ _ hz').2
    have hi'' := reach_pair h hy hij hi
    rw [dist_comm] at hi'
    linarith [dist_triangle (y i) z (y j)]
  have block (i : Fin k) :
      2*d*(log (safe x i)-capCost) ≤ Grid.charge (s i)*(probes y ε i).read Q f.1 := by
    apply circle_bound f (y i) h.pos (hc i)
    intro z hz
    have hzero (j : Fin k) (_ : j ∈ univ) (hj : j ≠ i) : c j * (u j).1 z = 0 := by
      suffices (u j).1 z = 0 by rw [this,mul_zero]
      by_contra hh
      obtain ⟨h1,h2⟩ := hu j z (subset_closure (show z ∈ Function.support (u j).1 from hh))
      have ht := reach_pair h hy hj h1
      rw [dist_comm] at h2
      linarith [dist_triangle (y j) z (y i), reach_min h.pos x i, sep_ge z (y i)]
    change _ ≤ _ * ∑ j, c j*(u j).1 z
    rw [sum_eq_single_of_mem i (mem_univ _) hzero]
    unfold c
    rw [← mul_assoc,mul_left_comm,mul_comm (Grid.charge _),←sq,charge_sq,mul_one]
    exact mul_le_mul_of_nonneg_left (hr i z hz) (by positivity)
  have hl := sum_le_sum (s:=univ) (fun i _ => block i)
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
  have hp := sum_le_sum (s:=univ) (fun i _ => he i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at hp
  have hbound := (comb_energy s u disj hd (energyRegion b Q)).trans
    (mul_le_mul_of_nonneg_left hp (by unfold stiffness; positivity))
  rw [mul_add, ← mul_assoc _ (2*π), show (2*d)^2 * stiffness d * (2*π) = 2*d by
    unfold stiffness; have := Real.pi_pos; field_simp; ring] at hbound
  refine le_trans ?_ (hv.1 (show 2 * (∑ i, Grid.charge (s i) * (probes y ε i).read Q
      (centerProbe b Q f)) - energy d (energyRegion b Q) f ∈ _ from ⟨f,ha,rfl⟩))
  rw [center_cancel f s h.pos hc hn]
  unfold loss lengthSum
  change energy d (energyRegion b Q) f ≤ _ at hbound
  linarith
end Debye.Contour
