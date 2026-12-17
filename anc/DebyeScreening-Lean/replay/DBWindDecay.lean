import DBPinRelease

/-! Exact off-centre Gaussian loss, also valid when some sites have zero
mass and the full box is not grounded. Only the integration slice needs
to be coercive. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Pins
open RealBox

variable {ι : Type} [DecidableEq ι] [Fintype ι] {B : RealBox ι} {I : Finset ι}

lemma fibre_even (B : RealBox ι) (I : Finset ι) (y : ι → ℝ) :
    fibre B I (-y) = fibre B I y := by
  unfold fibre
  rw [←integral_neg_eq_self (fun u => B.weight (-y + put I u)) volume]
  congr 1
  ext u
  rw [map_neg,show -y + -put I u = (-1:ℝ) • (y+put I u) by simp,weight,B.q_smul]
  simp only [weight,phaseSum,Pi.smul_apply,smul_eq_mul,neg_one_mul,Real.cos_neg]
  norm_num

lemma Admits.weak_gauss (h : Admits B I) (ha : ∀ i,0 ≤ B.activity i) :
    ∃ C : ℝ, ∀ (x : ι → ℝ) (r : ℝ), (∀ v,r ≤ B.q (x+put I v)) →
      fibre B I x * Real.exp (r/2) ≤ C := by
  obtain ⟨c,hc,hl⟩ := h.lower
  let g := fun v : I → ℝ => Real.exp ((∑ i,B.activity i)+1/2) *
    Real.exp (-(c/4) * sqnorm v)
  have hi : Integrable g :=
    (integrable_radial (ι:=I) (by positivity : 0 < c/4)).const_mul _
  refine ⟨∫ v,g v,fun x r hr => ?_⟩
  let f := fun v => B.q (x+put I v)
  have hb : BddBelow (Set.range f) := ⟨r,by rintro _ ⟨v,rfl⟩; exact hr v⟩
  obtain ⟨u,hu⟩ := exists_lt_of_ciInf_lt (f:=f) (lt_add_one (⨅ v,f v))
  have hu' : B.q (x+put I u) < (⨅ v,f v) + 1 := hu
  unfold fibre
  rw [← integral_add_right_eq_self (fun u => B.weight (x+put I u)) u,← integral_mul_const]
  apply integral_mono (((measurePreserving_add_right volume u).integrable_comp_of_integrable
    (h.weight_int ha x)).mul_const _) hi
  intro v
  have hp := B.par (x+put I (v+u)) (x+put I u)
  rw [show x+put I (v+u)+(x+put I u)=
      (2:ℝ) • (x+put I ((1/2:ℝ) • v + u)) by
      rw [map_add,map_add,map_smul]; ext; simp; ring,
    show x+put I (v+u)-(x+put I u) = put I v by rw [map_add];abel,
    B.q_smul] at hp
  have hz : (⨅ v,f v) ≤ B.q (x+put I ((1/2:ℝ) • v + u)) := ciInf_le hb _
  have hr' : r ≤ (⨅ v,f v) := le_ciInf hr
  have hact : B.phaseSum (x + put I (v+u)) ≤ ∑ i,B.activity i :=
    sum_le_sum fun i _ => mul_le_of_le_one_right (ha _) (Real.cos_le_one _)
  change B.weight (x + put I (v+u)) * Real.exp (r/2) ≤ g v
  unfold g
  rw [weight,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith only [hp,hz,hu',hl v,hact,hr']

end Debye.Pins
