import DBDilation

/-! All three Gaussian reference laws transport exactly, including
centering and the one common compact zero mode. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.Dilation

variable (r : ℝ) (hr : 0 < r)

def probe : Probe → Probe
  | .test f => .test (test r hr f)
  | .circle x ε => .circle (r • x) (r * ε)

lemma pull_surj : Function.Surjective (pull r hr) := by
  intro u
  refine ⟨pull r⁻¹ (inv_pos.mpr hr) u,Subtype.ext <| funext fun x => ?_⟩
  simp only [pull,inv_inv,smul_inv_smul₀ hr.ne']

lemma allowed_iff (q : Square) (b : Wall) (u : Test) :
    allowed b (box r hr q) (pull r hr u) ↔ allowed b q u := by
  have h (x : Plane) : x ∈ tsupport (pull r hr u).1 ↔ r⁻¹ • x ∈ tsupport u.1 := by
    have hp : tsupport (pull r hr u).1 ⊆ (fun x : Plane => r⁻¹ • x) ⁻¹' tsupport u.1 :=
      closure_minimal (fun _ hx => subset_tsupport _ hx)
        ((isClosed_tsupport u.1).preimage (show Continuous (fun x : Plane => r⁻¹ • x) by fun_prop))
    have hq : tsupport u.1 ⊆ (fun x : Plane => r • x) ⁻¹' tsupport (pull r hr u).1 := by
      refine closure_minimal ?_ ((isClosed_tsupport (pull r hr u).1).preimage (show Continuous (fun x : Plane => r • x) by fun_prop))
      intro y hy
      apply subset_tsupport
      change (pull r hr u).1 (r • y) ≠ 0
      simp only [pull,inv_smul_smul₀ hr.ne']
      exact hy
    refine ⟨fun hx => hp hx,fun hx => ?_⟩
    simpa only [mem_preimage,smul_inv_smul₀ hr.ne'] using hq hx
  unfold allowed
  apply forall_congr'
  intro _
  constructor
  · intro hp x hx
    rw [← inside r hr q x]
    apply hp
    simpa only [h,inv_smul_smul₀ hr.ne'] using hx
  · intro hp x hx
    exact (inside' r hr q x).mpr (hp ((h x).mp hx))

lemma deriv (u : Test) (x v : Plane) : fderiv ℝ (pull r hr u).1 x v =
    r⁻¹ * fderiv ℝ u.1 (r⁻¹ • x) v := by
  have hh : HasFDerivAt (fun y : Plane => r⁻¹ • y)
      (r⁻¹ • ContinuousLinearMap.id ℝ Plane) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_smul (r⁻¹)
  change fderiv ℝ (u.1 ∘ fun y : Plane => r⁻¹ • y) x v = _
  rw [fderiv_comp x (u.diff _) hh.differentiableAt,hh.fderiv,
    ContinuousLinearMap.comp_apply,smul_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]

lemma energy_eq (q : Square) (b : Wall) (u : Test) (d : ℝ) :
    energy d (energyRegion b (box r hr q)) (pull r hr u) = energy d (energyRegion b q) u := by
  let F (x : Plane) := (fderiv ℝ u.1 x (1,0))^2 + (fderiv ℝ u.1 x (0,1))^2
  have hu (p : Square) : MeasurableSet (energyRegion b p) := by
    unfold energyRegion
    split
    · exact MeasurableSet.univ
    · exact open_inside _
  have hw (x : Plane) : r • x ∈ energyRegion b (box r hr q) ↔ x ∈ energyRegion b q := by
    unfold energyRegion
    split
    · rfl
    · exact inside r hr q x
  have h (x : Plane) :
      (fderiv ℝ (pull r hr u).1 x (1,0)) ^ 2 + (fderiv ℝ (pull r hr u).1 x (0,1)) ^ 2 =
      (r^2)⁻¹ * F (r⁻¹ • x) := by
    rw [deriv,deriv,mul_pow,mul_pow,inv_pow,← mul_add]
  unfold energy
  simp_rw [h]
  rw [integral_const_mul,region_scale r hr (hu _) (hu _) hw F,smul_eq_mul,inv_mul_cancel_left₀
    (pow_ne_zero _ hr.ne')]

lemma center_eq (q : Square) (b : Wall) (u : Test) :
    centerProbe b (box r hr q) (pull r hr u) =
      fun x => centerProbe b q u (r⁻¹ • x) := by
  funext x
  unfold centerProbe
  split
  · rfl
  · simp only [pull,average_in]

lemma read_eq (q : Square) (u : Plane → ℝ) (p : Probe) :
    Probe.read (box r hr q) (fun x => u (r⁻¹ • x)) (probe r hr p) = Probe.read q u p := by
  cases p with
  | test f =>
    simp only [probe,Probe.read,test,Test.scale,pull,mul_assoc]
    rw [integral_const_mul,integral_in r hr q (fun y => f.1 y * u y),
      smul_eq_mul,inv_mul_cancel_left₀ (pow_ne_zero _ hr.ne')]
  | circle x ε =>
    have hce : (0 < r*ε ∧ r • x ∈ (box r hr q).core (r*ε)) ↔ 0 < ε ∧ x ∈ q.core ε :=
      and_congr (mul_pos_iff_of_pos_left hr) (core r hr q x ε)
    simp only [probe,Probe.read]
    split
    · rename_i hh
      rw [ite_eq_left (hce.mp hh)]
      unfold Real.circleAverage
      have h (θ : ℝ) :
          r⁻¹ • ((circleMap ⟨(r • x).1,(r • x).2⟩ (r*ε) θ).re,
            (circleMap ⟨(r • x).1,(r • x).2⟩ (r*ε) θ).im) =
          ((circleMap ⟨x.1,x.2⟩ ε θ).re,(circleMap ⟨x.1,x.2⟩ ε θ).im) := by
        ext <;> simp [circleMap] <;> field_simp
      simp only [h]
    · rename_i hh
      rw [ite_eq_right (mt hce.mpr hh)]

lemma energySet_eq (q : Square) (b : Wall) (d : ℝ) {n : ℕ}
    (p : Fin n → Probe) (a : Fin n → ℝ) :
    gaussianEnergySet b (box r hr q) d (probe r hr ∘ p) a = gaussianEnergySet b q d p a := by
  ext s
  simp only [gaussianEnergySet,mem_ofPred_eq]
  rw [(pull_surj r hr).exists]
  simp only [allowed_iff,energy_eq,center_eq,Function.comp_apply,read_eq]

lemma angle_eq (q : Square) (b : Wall) {n : ℕ}
    (p : Fin n → Probe) (a : Fin n → ℝ) :
    angleFactor b (box r hr q) (probe r hr ∘ p) a = angleFactor b q p a := by
  have h (i : Fin n) : Probe.read (box r hr q) 1 (probe r hr (p i)) =
      Probe.read q 1 (p i) := read_eq r hr q 1 _
  simp only [angleFactor,Function.comp_apply,h]

variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} {X : Ω → Probe → ℝ}
    {q : Square} {b : Wall} {d : ℝ}

lemma gaussian (hg : GaussianBox b (box r hr q) d ρ X) :
    GaussianBox b q d ρ (fun a => X a ∘ probe r hr) := by
  refine ⟨hg.1,Measurable.of_eval (fun i => (measurable_pi_apply _).comp hg.2.1),
    fun ε hε => ?_,fun n p a => ?_⟩
  · exact (hg.2.2.1 _ (mul_pos hr hε)).comp
      (show Measurable (fun z : Ω × Plane => (z.1,r • z.2)) by fun_prop)
  · obtain ⟨v,hv,hp⟩ := hg.2.2.2 n (probe r hr ∘ p) a
    rw [energySet_eq] at hv
    rw [angle_eq] at hp
    exact ⟨v,hv,hp⟩

end Debye.Dilation
