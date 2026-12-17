import DBWave
open Finset MeasureTheory ProbabilityTheory
noncomputable section
namespace Debye.Grid
open Shell
variable {n m r : ℕ}


def shade (p:Site n) (r:ℕ) : Set (Heights n) :=
  {x | ∃ a, ∀j,shellIdx p j≤r → x j=a}

def shadeMap (p:Site n) (r:ℕ) : Heights n →L[ℝ] Heights n :=
  ContinuousLinearMap.pi (fun j => if shellIdx p j ≤ r then
    (ContinuousLinearMap.proj j : Heights n →L[ℝ] ℝ) - (ContinuousLinearMap.proj p : Heights n →L[ℝ] ℝ) else 0)

lemma shade_value (p j:Site n) (r:ℕ) (x:Heights n) :
    shadeMap p r x j = if shellIdx p j ≤ r then x j - x p else 0 := by
  by_cases h : shellIdx p j ≤ r <;> simp [shadeMap,h]

lemma shade_zero (p:Site n) (r:ℕ) (x:Heights n) (hx:x∈shade p r) :
    shadeMap p r x=0 := by
  obtain ⟨a,ha⟩ := hx
  ext j
  rw [shade_value,Pi.zero_apply]
  split
  · exact sub_eq_zero.mpr ((ha _ (by assumption)).trans (ha p (by simp [shellIdx,Nat.dist])).symm)
  · rfl

lemma shade_agree (p:Site n) (r:ℕ) (x:Heights n) :
    x-shadeMap p r x ∈ shade p r := by
  refine ⟨x p,fun j hj => ?_⟩
  rw [Pi.sub_apply,shade_value,ite_eq_left hj,sub_sub_cancel]

lemma gradient_shift (x:Heights n) (a t:ℝ) :
    grad (fun j => t*(x j-a)) = t^2*grad x := by
  unfold grad
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  unfold diffCost
  ring

lemma shaded_dual {d:ℝ} (p b:Site n) (hd:0<d) (hr:0<r)
    (u : StrongDual ℝ (Heights n)) (hu : ∀ x∈shade p r,u x=0) (x:Heights n) (c:ℝ) :
    2*c*u x - stiffness d * c^2 * grad (localize p r x) ≤
      (anchor b d).dualVar u.toLinearMap := by
  let y := localize p r x
  let z := fun j => y j-y b
  have he : u z = u x := sub_eq_zero.mp (by
    rw [←map_sub]
    refine hu _ ⟨-centreMean p r x-y b, fun j hj => ?_⟩
    change y j-y b-x j = _
    rw [show y j = x j-centreMean p r x from localize_core hr hj x]
    ring)
  have hh := ((anchor b d).dualVar_isLUB (anchored b d hd) u.toLinearMap).1
    ⟨c • z,rfl⟩
  have h0 : grad (c • z) = c^2*grad y := gradient_shift y (y b) c
  rw [anchor_base,h0,Pi.smul_apply, smul_eq_mul, show z b=0 from sub_self _] at hh
  change 2*u (c • z) - _ ≤ _ at hh
  rw [map_smul,smul_eq_mul,he] at hh
  convert hh using 1
  change 2*c*u x - stiffness d * c^2 * grad y = _
  ring

variable {ι:Type} [Fintype ι] {p : ι → Site n} {A c d σ:ℝ}
variable {u : ι → StrongDual ℝ (Heights n)}

lemma Multiplicity.anchor_dual (hp:Multiplicity p r A) (hc : 0<c)
    (hs : 402*A*c ≤ 1) (hr:0<r) (b:Site n) (hd:0<d)
    (hu:∀ i,∀ x∈shade (p i) r,u i x=0) :
    c * (anchor b d).dualVar (∑ i,u i).toLinearMap ≤
      ∑ i, (anchor b d).dualVar (u i).toLinearMap := by
  rw [←le_div_iff₀' hc]
  apply ((anchor b d).dualVar_isLUB (anchored b d hd) _).2
  rintro z ⟨x,rfl⟩
  rw [le_div_iff₀' hc]
  apply le_trans _ (sum_le_sum (s:=univ) (fun i _ => shaded_dual (p i) b hd hr (u i) (hu i) x c))
  rw [sum_sub_distrib,←mul_sum,←mul_sum, anchor_base]
  change c * (2*(∑ i,u i) x-_) ≤ _
  rw [_root_.sum_apply]
  have h1 := hp.local_budget hr x
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
  have h3 := mul_le_mul_of_nonneg_left hs (mul_nonneg hc.le (grad_nonneg x))
  have h4 : c^2 * ∑ i, grad (localize (p i) r x) ≤ c * grad x := by
    linarith only [h2,h3]
  have hk : 0<stiffness d := by unfold stiffness; positivity
  linarith only [mul_le_mul_of_nonneg_left h4 hk.le,mul_nonneg hc.le (sq_nonneg (x b))]

lemma Multiplicity.noise_dual (hp:Multiplicity p r A) (hc : 0<c)
    (hs : 402*A*c ≤ 1) (hu:∀ i,∀ x∈shade (p i) r,u i x=0)
    (y:Site n) (x:Heights n) (hx:∀ z,z ≠ y → x z=0) :
    c*(∑ i,u i x)^2 ≤ ∑ i,(u i x)^2 := by
  let s := univ.filter (fun i => shellIdx (p i) y ≤ 4*r)
  have he : ∑ i,u i x = ∑ i ∈ s,u i x := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro i hi hi'
    refine hu i _ ⟨0,fun z hz => hx z ?_⟩
    rintro rfl
    exact hi' (mem_filter.mpr ⟨hi,by omega⟩)
  rw [he]
  apply (mul_le_mul_of_nonneg_left (sum_range_cs s (fun i => u i x)) hc.le).trans
  rw [←mul_assoc]
  have hl : (s.card:ℝ) ≤ A := hp y
  have hl' : c * (s.card:ℝ) ≤ 1 := by
    linarith only [hs,mul_le_mul_of_nonneg_left hl hc.le]
  exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) hl').trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => sq_nonneg _))

lemma Multiplicity.wave_budget (hp:Multiplicity p r A) (hc : 0<c)
    (hs : 402*A*c ≤ 1) (hr:0<r) (b:Site n) (hd:0<d) (hσ:0≤σ) :
    GBL.Budget (waveGaussian b hd σ) (fun i => shade (p i) r) c := by
  intro u hu
  simp_rw [wave_Q b hd hσ]
  rw [sum_add_distrib,mul_add,←mul_sum]
  apply add_le_add (hp.anchor_dual hc hs hr b hd hu)
  rw [mul_left_comm, sum_comm]
  apply mul_le_mul_of_nonneg_left _ hσ
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  rw [_root_.sum_apply]
  refine hp.noise_dual hc hs hu y _ ?_
  intro z hz
  simp [Pi.basisFun_apply,hz]

end Debye.Grid

