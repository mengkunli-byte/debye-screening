import DBTwistActivate

/-! The finite test field is linear even for walls with a common angle.
The proof uses characteristic functions before the interaction is applied. -/
open MeasureTheory Filter Topology Set Finset
noncomputable section
namespace Debye

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}
  {q : Square} {d z Z : ℝ} {b : Wall} {k : ℕ} {ν : Law}

lemma gaussian_zero {u : Ω → ℝ} (hu : Measurable u) [IsProbabilityMeasure μ]
    (h : ∀ t : ℝ, (∫ a, phase (t*u a) ∂μ) = 1) : ∀ᵐ a ∂μ, u a = 0 := by
  have he : μ.map u = Measure.dirac 0 := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply_real, charFun_dirac, integral_map hu.aemeasurable
      (by fun_prop : Continuous (fun x : ℝ => Complex.exp ((t:ℂ)*x*Complex.I))).aestronglyMeasurable]
    simpa only [phase,Complex.ofReal_mul,mul_comm Complex.I,inner_zero_left,
      Complex.ofReal_zero,zero_mul,Complex.exp_zero] using h t
  exact (ae_map_iff hu.aemeasurable (measurableSet_singleton (0:ℝ))).mp
    (show ∀ᵐ x ∂μ.map u, x = 0 by rw [he]; simp)

lemma GaussianBox.zero_char (hg : GaussianBox b q d μ X) (hd : 0 < d)
    (p : Fin k → Probe) (a : Fin k → ℝ)
    (h : ∀ u : Plane → ℝ, Continuous u → (∑ i,a i*(p i).read q u) = 0) :
    (∫ ω, phase (∑ i,a i*X ω (p i)) ∂μ) = 1 := by
  obtain ⟨v,hv,he⟩ := hg.2.2.2 _ p a
  have uc (f : Test) : Continuous (centerProbe b q f) := by
    unfold centerProbe
    split
    · exact f.2.1.continuous
    · exact f.2.1.continuous.sub continuous_const
  have h0 : v = 0 := by
    apply le_antisymm
    · apply hv.2
      rintro x ⟨f,_,rfl⟩
      rw [h _ (uc f),← Energy.vector_norm hd]
      linarith [sq_nonneg ‖Energy.vector d (energyRegion b q) f‖]
    · apply hv.1
      let f : Test := ⟨0,contDiff_const,HasCompactSupport.zero⟩
      refine ⟨f,fun _ => by simp [f],?_⟩
      rw [h _ (uc f)]
      simp [energy,f]
  rw [he,h0,angleFactor,h 1 continuous_one]
  split
  · simp
  · simpa only [neg_zero,zero_div,Real.exp_zero,Complex.ofReal_one,one_mul] using! Grid.angleChar_zero

theorem FiniteLaw.linear (h : FiniteLaw d z b q ν Z) (hd : 0 < d) : RealLinear ν := by
  obtain ⟨Ω,m,μ,X,V,hg,hv,_,_,rfl⟩ := h
  have := hg.1
  intro f g u r hu
  refine (ae_map_iff (raw_meas hg hv).aemeasurable
    (measurableSet_eq_fun (measurable_eval u)
      ((measurable_eval f).add (measurable_const.mul (measurable_eval g))))).mpr ?_
  refine Eventually.filter_mono (tilted_absolutelyContinuous μ _).ae_le ?_
  let G := fun a => X a (.test u) - (X a (.test f) + r * X a (.test g))
  have hm (v : Test) := (measurable_pi_apply (.test v)).comp hg.2.1
  apply (gaussian_zero (u:=G) ((hm u).sub ((hm f).add (measurable_const.mul (hm g)))) (μ:=μ) ?_).mono
  · exact fun a ha => sub_eq_zero.mp ha
  intro t
  let p : Fin 3 → Probe := ![.test u,.test f,.test g]
  let c : Fin 3 → ℝ := ![t,-t,-t*r]
  have hz (v : Plane → ℝ) (hc : Continuous v) :
      (∑ i,c i*(p i).read q v)=0 := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
      p,c,Matrix.cons_val_zero,Matrix.cons_val_succ,Probe.read]
    have h' (y : Plane) : u.1 y * v y = f.1 y*v y + r*(g.1 y*v y) := by rw [hu];ring
    simp_rw [h']
    rw [integral_add (f.int_mul v hc).integrableOn ((g.int_mul v hc).integrableOn.const_mul _),
      integral_const_mul]
    ring
  rw [←hg.zero_char hd p c hz]
  refine integral_congr_ae (ae_of_all _ (fun a => congrArg phase ?_))
  simp [p,c,G,Fin.sum_univ_succ]
  ring

lemma RealLinear.combo (h : RealLinear ν) (a : Fin k → ℝ) (f : Fin k → Test) :
    ∀ᵐ x ∂ν, x.1 (Contour.comb a f) = ∑ i,a i*x.1 (f i) := by
  induction k with
  | zero =>
    let u := Contour.comb a f
    filter_upwards [h u u u 1 (fun x => by simp [u,Contour.comb,Contour.combfn])] with x hx
    rw [Finset.univ_eq_empty,sum_empty]
    change x.1 u = 0
    linarith
  | succ n ih =>
    let u := Contour.comb (Fin.tail a) (Fin.tail f)
    have he : ∀ x, (Contour.comb a f).1 x = u.1 x + a 0 * (f 0).1 x := by
      intro x
      simp only [u,Contour.comb,Contour.combfn,Fin.sum_univ_succ,Fin.tail]
      exact add_comm _ _
    filter_upwards [h u (f 0) (Contour.comb a f) (a 0) he,ih (Fin.tail a) (Fin.tail f)] with x hx ht
    rw [hx,Fin.sum_univ_succ,add_comm]
    exact congrArg (_ + ·) ht
end Debye
#print axioms Debye.FiniteLaw.linear
