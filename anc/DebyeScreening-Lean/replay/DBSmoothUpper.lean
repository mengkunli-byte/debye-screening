import DBHatRead
import DBSmoothLower
import DBMassCoercive

/-! # Interpolation upper bound: full Gaussian duality for smooth sources
in both the Dirichlet and Neumann meshes. -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.Grid
open Hat

variable {b : Wall} {q : Square} {d : ℝ} {n : ℕ}

lemma center_scale (b : Wall) (t : ℝ) (u : Heights n) :
    centerAt b (t • u) = t • centerAt b u := by
  funext i
  by_cases h : b=.D
  · simp [h,centerAt]
  simp only [centerAt,ite_eq_right h,centered,averageH,Pi.smul_apply,smul_eq_mul,← mul_sum,mul_sub,mul_div_assoc]

lemma center_q (d : ℝ) (b : Wall) (u : Heights n) :
    (box n d 0 0 b).q (centerAt b u) = (box n d 0 0 b).q u := by
  by_cases h : b = .D
  · rw [centerAt,ite_eq_left h]
  rw [centerAt,ite_eq_right h]
  simp [RealBox.q,box,h,centered,sub_sub_sub_cancel_right]

lemma mesh_q_nonneg (hd : 0 < d) (b : Wall) (u : Heights n) :
    0 ≤ (box n d 0 0 b).q u := by
  rw [cost_decomp]
  exact mul_nonneg (by unfold stiffness; positivity)
    (add_nonneg (rim_nonneg _ _) (grad_nonneg _))

lemma price_approx {L l : ℝ} {N : ℕ} {ε : ℝ} (G : Frame q (order q N) b L l)
    (f : Test) (p : ∀ i, |testArray q N f i - bill G f i| ≤ ε*(mesh N)^2)
    (u : Heights (order q N)) :
    |(∑ i, testArray q N f i * centerAt b u i) - ∑ i, bill G f i * centerAt b u i| ≤
      ε*(mesh N ^2 * ∑ i, |centerAt b u i|) := by
  rw [← sum_sub_distrib,← mul_assoc,mul_sum]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ => ?_)
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (p i) (abs_nonneg _)

lemma bill_approx {L l : ℝ} {N : ℕ} [NeZero (order q N)] (G : Frame q (order q N) b L l)
    (f : Test) (u : Heights (order q N)) (t : ℝ) :
    (Probe.test f).read q (centerProbe b q (G.trial (centerAt b (t • u)))) =
      t * ∑ i, bill G f i * centerAt b u i := by
  rw [probe_read,center_scale,mul_sum]
  exact sum_congr rfl fun i _ => by simp [mul_left_comm]

lemma loss_parameters {M a C : ℝ} (h : M < a) (hC : 0 < C) :
    ∃ t L ε : ℝ, 0 < t ∧ 1 < L ∧ 0 < ε ∧
      M + 2*t*ε*C ≤ t*a ∧ L*t + 2*ε*C ≤ 1 := by
  have ht : Tendsto (fun t : ℝ => t*a) (𝓝[<] 1) (𝓝 a) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) from
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const a
  obtain ⟨t,ht,ht₀,ht₁⟩ := ((ht.eventually (lt_mem_nhds h)).and
    ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
      (self_mem_nhdsWithin (s:=Set.Iio 1)))).exists
  change t < 1 at ht₁
  obtain ⟨L,hL,hL'⟩ := exists_between (one_lt_inv₀ ht₀ |>.mpr ht₁)
  have hs : 0 < 1-L*t := sub_pos.mpr (by rw [← one_div] at hL'; exact (lt_div_iff₀ ht₀).mp hL')
  obtain ⟨ε,hε,hε'⟩ := exists_between (lt_min
    (div_pos (sub_pos.mpr ht) (show 0 < 2*t*C by positivity))
    (div_pos hs (show 0 < 2*C by positivity)))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hε'
  rw [lt_div_iff₀ (by positivity)] at h₁ h₂
  exact ⟨t,L,ε,ht₀,hL,hε,by linarith,by linarith⟩

lemma priced_score {M a t L ε C q₀ X Y : ℝ}
    (ht : 0 < t) (h₁ : M + 2*t*ε*C ≤ t*a) (h₂ : L*t + 2*ε*C ≤ 1)
    (hq : 0 ≤ q₀) (hp : |X-Y| ≤ ε*(C*(1 + q₀)))
    (hM : 2*(t*Y) - L*(t^2*q₀) ≤ M) : 2*X-q₀ ≤ a := by
  apply le_of_mul_le_mul_left _ ht
  linarith only [h₁,hM,mul_le_mul_of_nonneg_right h₂ (mul_nonneg ht.le hq),
    mul_le_mul_of_nonneg_left (abs_le.mp hp).2 ht.le]

theorem smooth_upper (hd : 0 < d) (hb : b ≠ .P) (f : Test) {M : ℝ}
    (hm : ∀ u : Test, allowed b q u →
      2*(Probe.test f).read q (centerProbe b q u) - energy d (energyRegion b q) u ≤ M)
    {a : ℝ} (ha : M < a) :
    ∀ᶠ N in atTop, ∀ y ∈ scores b d (testArray q N f), y ≤ a := by
  obtain ⟨C,hC,hc⟩ := mass_abs (q:=q) hd b
  obtain ⟨t,L,ε,ht,hL,hε,h₁,h₂⟩ := loss_parameters ha hC
  obtain ⟨R⟩ := Hat.build hL
  filter_upwards [hc,bill_price (L:=L) q b f ε hε] with N hN hB y hy
  obtain ⟨u,rfl⟩ := hy
  let _ : NeZero (order q N) := ⟨(Grid.order_pos q N).ne'⟩
  let G := table R q b N
  have h := hm (G.trial (centerAt b (t • u))) (G.valid _)
  rw [bill_approx G] at h
  have hE := G.energy_bound (centerAt b (t • u)) hd hb
  rw [center_q,RealBox.q_smul] at hE
  exact priced_score ht h₁ h₂ (mesh_q_nonneg hd b u)
    ((price_approx G f (hB G) u).trans
      (mul_le_mul_of_nonneg_left (hN u) hε.le)) (le_trans (sub_le_sub_left hE _) h)

theorem smooth_limit (hd : 0 < d) (hb : b ≠ .P) (f : Test) {M : ℝ} {v : ℕ → ℝ}
    (hm : IsLUB {z | ∃ u : Test, allowed b q u ∧
      z = 2*(Probe.test f).read q (centerProbe b q u) - energy d (energyRegion b q) u} M)
    (hv : ∀ N, IsLUB (scores b d (testArray q N f)) (v N)) :
    Tendsto v atTop (𝓝 M) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    have H : ∃ u : Test, allowed b q u ∧ a <
        2*(Probe.test f).read q (centerProbe b q u) - energy d (energyRegion b q) u := by
      by_contra! hn
      exact ha.not_ge (hm.2 (by rintro y ⟨u,hu,rfl⟩; exact hn u hu))
    obtain ⟨u,hu,hu'⟩ := H
    filter_upwards [smooth_lower hd hb f u hu hu'] with N hn
    obtain ⟨y,hy,he⟩ := hn
    exact he.trans_le ((hv N).1 hy)
  · intro a ha
    obtain ⟨a',ha',ha''⟩ := exists_between ha
    have H := smooth_upper hd hb f (q:=q) (M:=M)
      (fun u hu => hm.1 ⟨u,hu,rfl⟩) ha'
    exact H.mono fun N hn => lt_of_le_of_lt ((hv N).2 (fun y hy => hn y hy)) ha''

end Debye.Grid
#print axioms Debye.Grid.smooth_limit
