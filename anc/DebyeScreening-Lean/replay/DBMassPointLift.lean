import DBRatioRestoreRisk
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Mass
open Grid RealBox Pins
variable {n k N : ℕ} {d A t : ℝ}


section
variable {ι : Type} [DecidableEq ι] [Fintype ι] {B : RealBox ι} {I : Finset ι}

def pay (i : ι) (x : ι → ℝ) := 1 - Real.cos (x i)

omit [DecidableEq ι] in
lemma pay_int {α : Type} [MeasurableSpace α] {μ : Measure α} {F : α → ι → ℝ}
    (hf : Measurable F) (hi : Integrable (fun u => B.weight (F u)) μ) (i : ι) :
    Integrable (fun u => B.weight (F u) * pay i (F u)) μ := by
  have hm : Measurable (pay i) := by unfold pay; fun_prop
  refine (hi.mul_const 2).mono' ((B.weight_cont.measurable.comp hf).mul
    (hm.comp hf)).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (B.weight_pos _)]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr (by
    unfold pay; constructor <;> linarith [Real.neg_one_le_cos (F u i), Real.cos_le_one (F u i)]))
    (B.weight_pos _).le

lemma pay_patch (h : Admits B I) (ha : ∀ i,0 ≤ B.activity i)
    (i : ι) (y : ι → ℝ) :
    fibre B I y * probe B I (pay i) ≤
      ∫ u,B.weight (y + put I u) * pay i (y + put I u) := by
  have hm (y : ι → ℝ) : Measurable (fun u => y + put I u) :=
    measurable_const.add (put I).continuous_of_finiteDimensional.measurable
  have hmi : Measurable (pay i) := by unfold pay; fun_prop
  have hv := h.weight_int ha 0
  simp only [zero_add] at hv
  have hw := B.weight_cont.measurable
  have hu := (put I).continuous_of_finiteDimensional.measurable
  rw [probe,←mul_div_assoc,div_le_iff₀ (h.pos ha 0)]
  simp only [fibre,zero_add]
  refine (replica_real I).cross ((hw.comp (hm y)).mul (hmi.comp (hm y))) (hw.comp (hm y))
    (hw.comp hu) ((hw.comp hu).mul (hmi.comp hu))
    (pay_int (hm y) (h.weight_int ha y) i) (h.weight_int ha y) hv (pay_int hu hv i) ?_
  intro c
  obtain ⟨f,hf⟩ := angle_ok.rank
  let V := fun x => put I x i + (y i + put I c i)/2
  have ht := (Aligned.Raises.refl (A:=B.aligned ha)).twist (y + put I c)
  rw [B.aligned_weight ha] at ht
  have ht' : KernelPSD (fun u v => B.weight (y+put I c+put I u+put I v) *
      B.weight (put I u-put I v)) :=
    fun m v r => ht m ((put I) ∘ v) r
  convert ht'.diag (fun x => f (V x)) using 1
  funext v w
  have e1 : (y+put I c+put I v+put I w) i = V v + V w := by
    simp only [V,Pi.add_apply]; ring
  have e2 : (put I v-put I w) i = V v - V w := by
    simp only [V,Pi.sub_apply]; ring
  simp only [map_add,map_sub,←add_assoc,pay]
  rw [e1,e2,←hf]
  ring

theorem pay_cut (h : B.Grounded) (ha : ∀ i,0≤B.activity i)
    (I : Finset ι) (i : ι) :
    probe B I (pay i) ≤ ∫ x,pay i x ∂B.law := by
  suffices hcut : ∀ H : Finset ι, probe B Hᶜ (pay i) ≤ ∫ x,pay i x ∂B.law by
    simpa using hcut Iᶜ
  intro H
  have h1 := release_pair H (B.weight_int h)
  have h2 := release_pair H (pay_int (F:=id) measurable_id (B.weight_int h) i)
  rw [B.eval,le_div_iff₀ (B.Z_pos h),mul_comm,Z,←h1.2]
  change _ ≤ ∫ x,B.weight (id x) * pay i (id x)
  rw [←h2.2,←integral_mul_const]
  exact integral_mono (h1.1.mul_const _) h2.1 fun v =>
    pay_patch (admits_all h Hᶜ) ha i (put H v)

end
end Debye.Mass
