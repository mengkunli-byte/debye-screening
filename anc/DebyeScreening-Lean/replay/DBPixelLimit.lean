import DBPixelPartition

/-! Bridge from multiple mesh poles to integrated circular insertions.
The hypothesis only identifies limits away from diagonals. A common
strict L^r estimate handles all collisions and boundary pixels. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye.Grid
open Contour Plasma

variable {q : Square} {k N : ℕ} {r : ℝ}

private lemma track_inside {x : Plane} (hx : x ∈ q.inside) :
    ∃ i, tracks q x i := by
  classical
  let i (N : ℕ) : Row q N :=
    if he : ∃ j : Row q N, x ∈ cell q.center (mesh N) j then he.choose
    else (⟨0,by simp [order]⟩,⟨0,by simp [order]⟩)
  refine ⟨i,?_⟩
  filter_upwards [inside_cells q hx] with N hn
  simp only [i,dite_eq_left hn]
  exact hn.choose_spec

private lemma avoid (q : Square) (k : ℕ) :
    ∀ᵐ x ∂cores q (-1) k, (x ∈ dom q 0 k → Function.Injective x) ∧
      (∀ i, ‖x i-q.center‖ ≠ q.radius) := by
  have h := ae_distinct q k
  rw [← restrict_dom,ae_restrict_iff' (dom_meas ..)] at h
  have h₀ : ∀ᵐ x ∂volume, ‖x-q.center‖ ≠ q.radius := by
    rw [ae_iff]
    simpa [Metric.sphere,dist_eq_norm] using Measure.addHaar_sphere volume q.center q.radius
  rw [← restrict_dom]
  apply ae_restrict_of_ae
  refine h.and (ae_all_iff.mpr fun i => ?_)
  rw [volume_pi]
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => (volume : Measure Plane)) i).ae h₀

private lemma pixel_ae (q : Square)
    (F : ∀ N, (Fin k → Row q N) → ℂ) (G : ℝ → (Fin k → Plane) → ℂ)
    {g : (Fin k → Plane) → ℂ}
    (he : ∀ x : Fin k → Plane, (∀ i, x i ∈ q.inside) → Function.Injective x →
      Tendsto (fun a => G a x) (𝓝[>] 0) (𝓝 (g x)) ∧
      ∀ p : ∀ N, Fin k → Row q N, (∀ i, tracks q (x i) (fun N => p N i)) →
        Tendsto (fun N => F N (p N)) atTop (𝓝 (g x))) :
    ∀ᵐ x ∂cores q (-1) k,
      Tendsto (fun N => liftMesh q N (F N) x) atTop (𝓝 ((dom q 0 k).indicator g x)) ∧
      Tendsto (fun N => (dom q (eps q N) k).indicator (G (eps q N)) x)
        atTop (𝓝 ((dom q 0 k).indicator g x)) := by
  filter_upwards [avoid q k] with x hx
  by_cases h : x ∈ dom q 0 k
  · have hi (i) : x i ∈ q.inside := by
      have := h i (Set.mem_univ _)
      simpa only [Square.core,Set.mem_ofPred_eq,add_zero,Square.inside] using this
    rw [Set.indicator_of_mem h]
    have hh := he x hi (hx.1 h)
    constructor
    · choose p hp using fun i => track_inside (hi i)
      apply (hh.2 (fun N i => p i N) hp).congr'
      have he' : ∀ᶠ N in atTop, ∀ i, x i ∈ cell q.center (mesh N) (p i N) :=
        eventually_all.mpr hp
      filter_upwards [he', eventually_gt_atTop 0] with N hN hn
      exact (lift_eval q hn (F N) (j:=fun i => p i N) (y:=x) fun i _ => hN i).symm
    · apply (hh.1.comp (eps_small q)).congr'
      have hc : ∀ᶠ N in atTop, ∀ i, x i ∈ q.core (eps q N) :=
        eventually_all.mpr fun i => (tendsto_const_nhds.add (eps_zero q)).eventually
          (gt_mem_nhds (show ‖x i-q.center‖+0 < q.radius from h i (Set.mem_univ _)))
      filter_upwards [hc] with N hN
      exact (Set.indicator_of_mem (show x ∈ dom q (eps q N) k from fun i _ => hN i)
        (G (eps q N))).symm
  rw [Set.indicator_of_notMem h]
  have hi : ∃ i, q.radius < ‖x i-q.center‖ := by
    by_contra! hn
    exact h fun i _ => by
      change ‖x i-q.center‖+0 < q.radius
      rw [add_zero]
      exact lt_of_le_of_ne (hn i) (hx.2 i)
  obtain ⟨i,hi⟩ := hi
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [outside_cells q hi] with N hN
    exact (lift_outside q N (F N) (y:=x) (fun j hj => hN (j i) (hj i (Set.mem_univ _)))).symm
  · apply tendsto_const_nhds.congr
    intro N
    symm
    apply Set.indicator_of_notMem
    intro hh
    have := hh i (Set.mem_univ _)
    change ‖x i-q.center‖ + eps q N < q.radius at this
    linarith [eps_pos q N]

private lemma enlarge (q : Square) (k : ℕ) (N : ℕ) :
    (cores q (-1) k).restrict (dom q (eps q N) k) = cores q (eps q N) k := by
  rw [← restrict_dom,← restrict_dom]
  refine Measure.restrict_restrict_of_subset ?_
  exact fun _ h i hi => (add_le_add_right (show -1 ≤ eps q N by linarith [eps_pos q N]) _).trans_lt
    (h i hi)

theorem pixel_limit (hr : 1 < r) (s : Fin k → Bool) (w : Fin k → Weight)
    (F : ∀ N, (Fin k → Row q N) → ℂ) (G : ℝ → (Fin k → Plane) → ℂ)
    (hF : ∃ C : ℝ, ∀ᶠ N in atTop, (mesh N ^ 2)^k * ∑ j, ‖F N j‖^r ≤ C)
    (hG : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0:ℝ), AEStronglyMeasurable (G a) (cores q a k) ∧
      Integrable (fun x => ‖G a x‖^r) (cores q a k) ∧
      (∫ x, ‖G a x‖^r ∂cores q a k) ≤ C)
    (he : ∀ x : Fin k → Plane, (∀ i, x i ∈ q.inside) → Function.Injective x →
      ∃ z : ℂ, Tendsto (fun a => G a x) (𝓝[>] 0) (𝓝 z) ∧
      ∀ p : ∀ N, Fin k → Row q N, (∀ i, tracks q (x i) (fun N => p N i)) →
        Tendsto (fun N => F N (p N)) atTop (𝓝 z))
    {z : ℂ} (ht : Tendsto (fun a => ∫ x, markedWeight s w x * G a x ∂cores q a k)
      (𝓝[>] 0) (𝓝 z)) :
    Tendsto (fun N => ∑ j : Fin k → Row q N,
      (∏ i, signed (∫ x in cell q.center (mesh N) (j i), w i x) (s i)) * F N j)
      atTop (𝓝 z) := by
  choose! g hg using he
  have h := pixel_ae q F G hg
  have := cores_finite q (-1) k
  obtain ⟨C,hF⟩ := hF
  obtain ⟨B,hG⟩ := hG
  obtain ⟨L,hL⟩ := markedWeight.bdd s w
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hm := markedWeight.measurable s w
  let A (N : ℕ) := liftMesh q N (F N)
  let D (N : ℕ) := (dom q (eps q N) k).indicator (G (eps q N))
  have he' := mesh_zero.eventually (gt_mem_nhds zero_lt_one)
  have hA : ∀ᶠ n in atTop, AEStronglyMeasurable (A n) (cores q (-1) k) ∧
      Integrable (fun x => ‖A n x‖^r) (cores q (-1) k) ∧
      (∫ x, ‖A n x‖^r ∂cores q (-1) k) ≤ C := by
    filter_upwards [hF,eventually_gt_atTop 0,he'] with N hN hn hs
    obtain ⟨hi,ht⟩ := lift_power q hn (F N) hr
    rw [← restrict_dom]
    refine ⟨(lift_meas ..).aestronglyMeasurable,hi.restrict,?_⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f:=fun x => ‖A N x‖^r) ?_]
    · exact ht.le.trans hN
    · intro x hx
      rw [show A N x = 0 from lift_supp q hn hs (F N) hx,norm_zero,
        Real.zero_rpow (zero_lt_one.trans hr).ne']
  have hD : ∀ᶠ n in atTop, AEStronglyMeasurable (D n) (cores q (-1) k) ∧
      Integrable (fun x => ‖D n x‖^r) (cores q (-1) k) ∧
      (∫ x, ‖D n x‖^r ∂cores q (-1) k) ≤ B := by
    filter_upwards [(eps_small q).eventually hG] with N hN
    have he : (fun x => ‖D N x‖^r) =
        (dom q (eps q N) k).indicator (fun x => ‖G (eps q N) x‖^r) := by
      funext x
      by_cases hx : x ∈ dom q (eps q N) k <;>
        simp [D,hx,Real.zero_rpow (zero_lt_one.trans hr).ne']
    rw [he]
    unfold D
    rw [aestronglyMeasurable_indicator_iff (dom_meas ..),integrable_indicator_iff (dom_meas ..),
      IntegrableOn,integral_indicator (dom_meas ..),enlarge]
    exact hN
  have hu := weighted_vitali hr hm hL hL0 hA (h.mono fun _ h => h.1)
  have hv := weighted_vitali hr hm hL hL0 hD (h.mono fun _ h => h.2)
  have hw : Tendsto (fun N => ∫ x, markedWeight s w x * D N x ∂cores q (-1) k)
      atTop (𝓝 z) := by
    refine (ht.comp (eps_small q)).congr fun N => ?_
    simp only [Function.comp_apply,D, ← Set.indicator_mul_right]
    rw [integral_indicator (dom_meas ..),enlarge]
  rw [tendsto_nhds_unique hw hv]
  apply hu.congr'
  filter_upwards [eventually_gt_atTop 0,he'] with N hn hs
  rw [← restrict_dom, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact lift_weight q N (F N) s w
  · intro x hx
    rw [show A N x = 0 from lift_supp q hn hs (F N) hx,mul_zero]

end Debye.Grid
