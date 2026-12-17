import DBRepresent

/-! # The Cameron–Martin source in the three gradient models

The inverse covariance applied to a compactly supported trial is its
actual scalar Laplacian, including at the ungrounded walls. -/
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
namespace Debye.Energy
variable {q : Square} {d : ℝ} {b : Wall} {f : Test}

lemma inner_component (U : Set Plane) (f g : Test) (hf : tsupport f.1 ⊆ U) :
    ⟪component U f, component U g⟫ = ∫ x, f.1 x * g.1 x := by
  rw [real_inner_comm]
  refine (l2_pair (test_lp U f) (test_lp U g)).trans ?_
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun h => hx (hf h)) _

lemma inner_vector (hd : 0 < d) (g : Test) {U : Set Plane} (hf : tsupport f.1 ⊆ U) :
    ⟪vector d U f, vector d U g⟫ = ∫ x,(f.source d).1 x * g.1 x := by
  have hk : 0 ≤ stiffness d := by unfold stiffness; positivity
  rw [vector,vector,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
    ← sq, Real.sq_sqrt hk,WithLp.prod_inner_apply]
  rw [inner_component U _ _ ((f.ts_dir _).trans hf),
    inner_component U _ _ ((f.ts_dir _).trans hf),
    (f.dir _).by_parts g, (f.dir _).by_parts g]
  let F := ((f.dir Test.e₁).dir Test.e₁)
  let G := ((f.dir Test.e₂).dir Test.e₂)
  change _ = ∫ x, -stiffness d * (F.1 x + G.1 x) * g.1 x
  simp_rw [mul_assoc,add_mul]
  rw [integral_const_mul,integral_add (F.int_mul _ g.2.1.continuous)
    (G.int_mul _ g.2.1.continuous)]
  unfold F G
  ring

lemma region_contains (b : Wall) (q : Square) : q.inside ⊆ energyRegion b q := by
  unfold energyRegion; split <;> simp

lemma test_read (g : Plane → ℝ) (hf : tsupport f.1 ⊆ q.inside) :
    (Probe.test f).read q g = ∫ x,f.1 x*g x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx =>
    mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun h => hx (hf h)) _

lemma source_one (d : ℝ) (hf : tsupport f.1 ⊆ q.inside) :
    (Probe.test (f.source d)).read q 1 = 0 := by
  rw [test_read _ ((f.ts_source _).trans hf)]
  simpa only [Pi.one_apply,mul_one] using (show (∫ x, (f.source d).1 x) = 0 from f.source_neutral d)

lemma read_offset (p : Probe) (b : Wall) (q : Square) (u : Test) :
    p.read q (centerProbe b q u) = p.read q u.1 - offset b q u * p.read q 1 := by
  rw [center_eq]
  simpa only [one_mul,Pi.one_apply,mul_one,neg_mul,sub_eq_add_neg] using
    (read_mix q p u.2.1.continuous (h:=1) continuous_const 1 (- offset b q u))

lemma source_rep (b : Wall) (hd : 0 < d) (hf : tsupport f.1 ⊆ q.inside) :
    Variation.Represents (vec b q d) (eval b q (.test (f.source d)))
      (vector d (energyRegion b q) f) := by
  refine ⟨subset_closure ⟨⟨f,fun _ => hf⟩,rfl⟩,fun u => ?_⟩
  rw [eval,read_offset,source_one d hf,mul_zero,sub_zero,
    test_read _ ((f.ts_source _).trans hf)]
  exact inner_vector hd _ (hf.trans (region_contains ..))

lemma source_energy (b : Wall) (hd : 0 < d) (hf : tsupport f.1 ⊆ q.inside) :
    ‖vector d (energyRegion b q) f‖^2 = energy d univ f := by
  rw [←real_inner_self_eq_norm_sq,inner_vector hd _ (hf.trans (region_contains ..)),
    ← vector_norm hd,←real_inner_self_eq_norm_sq,inner_vector hd _ (subset_univ _)]

end Debye.Energy
