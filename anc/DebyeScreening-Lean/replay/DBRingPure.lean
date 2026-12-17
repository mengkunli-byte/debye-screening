import DBTestKernel
/-! A bounded real-observation phase can be carried through the finite
Fubini formula. The squared field kernel on two copies of the cut box is
a single kernel with doubled marks and reversed signs on the second half. -/
open MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Debye
open Grid Contour

variable {k l : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Probe → ℝ} {b : Wall} {Q : Square} {d a : ℝ}

theorem GaussianBox.ring_eq (hg : GaussianBox b Q d μ X) (he : 0 < a)
    (c : Fin l → ℝ) (f : Fin l → Test) (s : Fin k → Bool) (w : Fin k → Weight) :
    Grid.charMixed (cutLaw Q d a μ X) c f s w =
      ∫ y, markedWeight s w y * mixedRing μ X d a c f s y ∂cores Q a k := by
  have := hg.1
  have := cores_finite Q a k
  have hm : Measurable (testPhase X c f) :=
    (show Continuous phase by unfold phase; fun_prop).measurable.comp
      (Finset.measurable_sum _ (fun i _ =>
        measurable_const.mul ((measurable_pi_apply (Probe.test (f i))).comp hg.2.1)))
  let F (ω : Ω) (y : Fin k → Plane) := testPhase X c f ω * (markedWeight s w y *
      phase (∑ i, Grid.charge (s i)*X ω (.circle (y i) a)))
  have hi : Integrable (Function.uncurry F) (μ.prod (cores Q a k)) := by
    obtain ⟨C,hC⟩ := markedWeight.bdd s w
    refine (integrable_const C).mono'
      (((hm.comp measurable_fst).mul (((markedWeight.measurable s w).comp measurable_snd).mul
        (hg.circ_meas he s))).aestronglyMeasurable) (ae_of_all _ (fun y => ?_))
    simp only [Function.uncurry,F,testPhase,norm_mul,Grid.phase_norm,mul_one,one_mul]
    exact hC _
  have ht (ω : Ω) : probeMix c f s w (cut Q d a (X ω)) =
      (a^(-d))^k • ∫ y, F ω y ∂cores Q a k := by
    rw [probeMix,vertex_cut,mul_smul_comm]
    unfold F
    rw [integral_const_mul]
    rfl
  rw [charMixed,cutLaw, integral_map (hg.cut_meas he).aemeasurable
    (measurable_probeMix c f s w).aestronglyMeasurable]
  simp only [Function.comp_apply, ht]
  rw [integral_smul, integral_integral_swap hi, ← integral_smul]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    dsimp only
    unfold mixedRing jointK
    rw [← integral_const_mul,← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun ω => by
      simp only [F,ringPhase,mul_smul_comm,mul_left_comm])

private def zipR (k : ℕ) : ((Fin k → Plane) × (Fin k → Plane)) ≃ᵐ (Fin (k+k) → Plane) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k => Plane)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => Plane) finSumFinEquiv)

private lemma zip_measure (Q : Square) (a : ℝ) (k : ℕ) :
    MeasurePreserving (⇑(zipR k)) ((cores Q a k).prod (cores Q a k)) (cores Q a (k+k)) := by
  have := Q.core_finite a
  have h := measurePreserving_sumPiEquivProdPi (X := fun _ => Plane)
    (fun _ : Fin k ⊕ Fin k => volume.restrict (Q.core a))
  exact (MeasurePreserving.symm _ h).trans (measurePreserving_piCongrLeft
    (α:=fun _ => Plane) (fun _ => volume.restrict (Q.core a)) finSumFinEquiv)

private lemma zip_l (x : (Fin k → Plane) × (Fin k → Plane)) (i : Fin k) :
    zipR k x (finSumFinEquiv (Sum.inl i : Fin k ⊕ Fin k)) = x.1 i :=
  MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => Plane) finSumFinEquiv
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k => Plane)).symm x) (Sum.inl i)

private lemma zip_r (x : (Fin k → Plane) × (Fin k → Plane)) (i : Fin k) :
    zipR k x (finSumFinEquiv (Sum.inr i : Fin k ⊕ Fin k)) = x.2 i :=
  MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => Plane) finSumFinEquiv
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k => Plane)).symm x) (Sum.inr i)

private def repeatSigns (s : Fin k → Bool) (i : Fin (k+k)) : Bool :=
  Sum.elim s (fun i => !(s i)) (finSumFinEquiv.symm i)

private lemma reverse_charge (s : Bool) : charge (!s) = -charge s := by
  cases s <;> simp [charge]

private lemma zip_kernel (s : Fin k → Bool) (x : (Fin k → Plane) × (Fin k → Plane)) :
    pureK μ (ringPhase X d a s) x = circleKernel μ X d a (repeatSigns s) (zipR k x) := by
  rw [pureK,circleKernel,← integral_smul]
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  dsimp only
  rw [← (finSumFinEquiv (m:=k) (n:=k)).sum_comp, Fintype.sum_sum_type]
  simp only [repeatSigns,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,zip_l,zip_r,
    reverse_charge,neg_mul,Finset.sum_neg_distrib,phase_add,ringPhase]
  have hn (u) : conj (phase u) = phase (-u) := by simp [phase,← Complex.exp_conj]
  simp only [pow_add,Complex.real_smul,map_mul,Complex.ofReal_mul,Complex.conj_ofReal,hn]
  ring

theorem GaussianBox.ring_pure (hg : GaussianBox b Q d μ X) (hd : 0<d)
    (he : 0<a) (hr : a≤Q.radius) (s : Fin k → Bool) {r t : ℝ}
    (hp : 0<r) (hq : d*r≤t) (hq1 : t<1) :
    (∫ x, ‖pureK μ (ringPhase X d a s) x‖^r ∂(cores Q a k).prod (cores Q a k)) ≤
      Onsager.coeff (uvCost d t r Q) (d/t*r) (k+k) := by
  simp_rw [zip_kernel]
  rw [(zip_measure Q a k).integral_comp' (fun y => ‖circleKernel μ X d a (repeatSigns s) y‖^r)]
  exact hg.kernel_Lp hd he hr _ hp hq hq1

end Debye
