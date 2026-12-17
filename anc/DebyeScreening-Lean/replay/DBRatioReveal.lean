import DBRatioSignOrder

/-! Conditional risk for an arbitrary estimator of a fixed linear
functional. The gate on the revealed real coordinates may restrict a
non-integrable ambient weight to a single fundamental strip. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Pins
open RealBox

variable {ι : Type} [DecidableEq ι] [Fintype ι] {H I : Finset ι} {B : RealBox ι}

lemma shifted_risk (B : RealBox ι) (ha : ∀ i,0 ≤ B.activity i)
    (I : Finset ι) (L : Module.Dual ℝ (ι → ℝ)) (y : ι → ℝ) (m : ℝ) :
    (∫ x,(B.aligned ha).risk (Aligned.along (pure I)) y 0 L m x ∂mix Empty I) =
      ∫ u,B.weight (y + put I u) * (L (y + put I u)-m)^2 := by
  have h : (Measure.count : Measure (Empty → ℤ)).real Set.univ = 1 := by
    rw [Subsingleton.eq_univ_of_nonempty (Set.singleton_nonempty (0 : Empty → ℤ)) |>.symm]
    simp [Measure.real]
  change (∫ z : (Empty → ℤ) × (I → ℝ), (B.aligned ha).weight 0 (y + put I z.2) *
    (L (y + put I z.2) - m)^2 ∂Measure.count.prod volume) = _
  simp only [B.aligned_weight ha]
  rw [integral_fun_snd (fun u => B.weight (y + put I u) * (L (y + put I u)-m)^2),h,one_smul]

lemma Admits.conditional_error (h : Admits B I) (ha : ∀ i,0 ≤ B.activity i)
    (L : Module.Dual ℝ (ι → ℝ)) (y : ι → ℝ) (m : ℝ) :
    probe B I (fun x => L x ^ 2) * fibre B I y ≤
      ∫ u,B.weight (y + put I u) * (L (y + put I u)-m)^2 := by
  have he := (h.proper ha).zero_optimal y 0 L m
  rw [shifted_risk,shifted_risk,mixed_fibre,mixed_fibre,le_div_iff₀ (h.pos ha y)] at he
  simpa only [zero_add,sub_zero,probe] using he

lemma release_pair (H : Finset ι) {f : (ι → ℝ) → ℝ}
    (hi : Integrable f) :
    Integrable (fun v => ∫ u,f (put H v + put Hᶜ u)) ∧
    (∫ v,∫ u,f (put H v + put Hᶜ u)) = ∫ x,f x := by
  have h : Integrable (fun u => f (put (Hᶜ ∪ H) u)) := by
    rw [show Hᶜ ∪ H = univ from by ext i; simp; tauto]
    let e : (univ : Finset ι) ≃ ι := ⟨Subtype.val,fun i => ⟨i,mem_univ i⟩,
      fun i => rfl,fun _ => rfl⟩
    let g := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e
    have hg : MeasurePreserving g := volume_measurePreserving_piCongrLeft _ _
    have he : ⇑(put (univ : Finset ι)) = ⇑g := by
      funext u i
      rw [put_mem _ (mem_univ i)]
      simp [g,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft,Equiv.piCongrLeft',e]
    rw [he]
    exact hg.integrable_comp_of_integrable hi
  have hu := release (I:=Hᶜ) (J:=H) (f:=f) (y:=0) disjoint_compl_left (by
    simpa only [zero_add] using h)
  simp only [zero_add] at hu
  refine ⟨hu.1,hu.2.trans ?_⟩
  rw [show Hᶜ ∪ H = univ from by ext i;simp;tauto]
  exact released f

theorem Admits.revealed (h : Admits B Hᶜ) (ha : ∀ i,0≤B.activity i)
    (L : Module.Dual ℝ (ι → ℝ)) (g : (ι → ℝ) → ℝ)
    (hH : ∀ x y : ι → ℝ,(∀ i∈H,x i=y i) → g x=g y)
    {S : Set (ι → ℝ)} (hS : MeasurableSet S)
    (hs : ∀ x y : ι → ℝ,(∀ i∈H,x i=y i) → (x∈S ↔ y∈S))
    (hm : IntegrableOn B.weight S)
    (hr : IntegrableOn (fun x => B.weight x * (L x-g x)^2) S) :
    probe B Hᶜ (fun x => L x ^ 2) * (∫ x in S,B.weight x) ≤
      ∫ x in S,B.weight x * (L x - g x)^2 := by
  have h1 := release_pair H (hm.integrable_indicator hS)
  have h2 := release_pair H (hr.integrable_indicator hS)
  rw [← integral_indicator hS,← integral_indicator hS,←h1.2,←h2.2,←integral_const_mul]
  apply integral_mono (h1.1.const_mul _) h2.1
  intro v
  have ht (u : ↥Hᶜ → ℝ) (i) (hi:i∈H) : (put H v + put Hᶜ u) i = put H v i := by
    rw [Pi.add_apply,put_not u (by simpa using hi),add_zero]
  have he (u) := hs _ _ (ht u)
  have hg (u) := hH _ _ (ht u)
  by_cases hh : put H v ∈ S
  · simpa [he,hh,hg,fibre] using h.conditional_error ha L (put H v) (g (put H v))
  simp [he,hh]

end Debye.Pins
