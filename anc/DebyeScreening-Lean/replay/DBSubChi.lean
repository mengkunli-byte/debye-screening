import DBSubVariance

/-! Uniform interior harmonic-extension estimates.  The harmonic
extension below minimizes the *quadratic* energy. It is not identified
with the conditional mean in the tilted field. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {B : RealBox ι} {I : Finset ι}

def sheet (I : Finset ι) : LinearReading ι := ∑ i ∈ I,LinearMap.proj i

omit [DecidableEq ι] [Fintype ι] in
lemma sheet_eval (I : Finset ι) (x : ι → ℝ) :
    sheet I x = ∑ i ∈ I,x i := by simp [sheet,LinearMap.sum_apply]

lemma raw_extension (h : B.Grounded) (ha : ∀ i,0 ≤ B.activity i)
    {V E : ℝ} (hv : (∫ x,(∑ i ∈ I,x i)^2 ∂B.law) ≤ V)
    (he : ∀ y : ι → ℝ,(∀ i ∉ I,y i = 0) → 2*(∑ i ∈ I,y i)-B.q y ≤ E) :
    (∫ x,(∑ i ∈ I,extension B I x i)^2 ∂B.law) ≤ 2*(V+E) := by
  obtain ⟨L,hL⟩ := ext_linear (admits_all h I)
  let f := sheet I
  let g := f.comp L
  have hv' : (∫ x,(f x)^2 ∂B.law) ≤ V := by simpa only [f,sheet_eval] using hv
  have hu : (∫ x,((f-g) x)^2 ∂B.law) ≤ E := by
    apply LinearReading.variance h ha
    intro x
    have hs : ∀ i ∉ I,(x-extension B I x) i = 0 := by
      intro i hi
      rw [Pi.sub_apply,ext_out _ _ _ _ hi,sub_self]
    have ht := he (x-extension B I x) hs
    rw [←sheet_eval,map_sub] at ht
    change 2*(sheet I x - sheet I (L x)) - B.q x ≤ _
    rw [hL]
    linarith only [ht,ext_residue (admits_all h I) x]
  have hw := LinearReading.diff h f (f-g)
  rw [sub_sub_cancel] at hw
  have hr := hw.trans (mul_le_mul_of_nonneg_left (add_le_add hv' hu) (by norm_num))
  simpa only [g,f,LinearMap.comp_apply,hL,sheet_eval] using hr

theorem point_extension (h : B.Grounded) (ha : ∀ i,0 ≤ B.activity i)
    {V E : ℝ} (hv : (∫ x,(∑ i ∈ I,x i)^2 ∂B.law) ≤ V)
    (he : ∀ y : ι → ℝ,(∀ i ∉ I,y i = 0) → 2*(∑ i ∈ I,y i)-B.q y ≤ E)
    {p : ι} {N : ℕ} (hn : 0 < N)
    (hs : ∀ x : ι → ℝ,0 ≤ x → (N:ℝ)^2 * extension B I x p ≤
      512 * (∑ i ∈ I,extension B I x i)) :
    (∫ x,(extension B I x p)^2 ∂B.law) ≤ 524288*(V+E)/(N:ℝ)^4 := by
  obtain ⟨L,hL⟩ := ext_linear (admits_all h I)
  let f := ((N:ℝ)^2) • (LinearMap.proj p).comp L
  let g := (512:ℝ) • (sheet I).comp L
  have hf (x) : f x = (N:ℝ)^2 * extension B I x p := by
    simp only [f,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,
      smul_eq_mul,hL]
  have hg (x) : g x = (512:ℝ) * (∑ i ∈ I,extension B I x i) := by
    simp only [g,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul,sheet_eval,hL]
  have hk := LinearReading.compare h (f:=f) (g:=g)
    (fun x hx => by rw [hf];exact mul_nonneg (sq_nonneg _) (ext_nonneg (admits_all h I) _ hx p))
    (fun x hx => by rw [hf,hg];exact hs x hx)
  simp only [hf,hg,mul_pow,integral_const_mul] at hk
  rw [le_div_iff₀ (by positivity),mul_comm,show (N:ℝ)^4 = ((N:ℝ)^2)^2 by ring]
  linarith only [hk,raw_extension h ha hv he]

end Debye.Pins
