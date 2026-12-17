import DBZoneCost
import DBGibbsGreen

/-! Green forms for zero-pinned subdomains, directly from lower-dimensional
Lebesgue measure; exterior sites are not auxiliary random coordinates. -/
open MeasureTheory Finset ProbabilityTheory
open scoped Classical NNReal
noncomputable section
namespace Debye.Tube
open RealBox
variable {ι : Type} [Fintype ι] (B : RealBox ι) (I : ι → Prop)

def fill : InPatch I →ₗ[ℝ] (ι → ℝ) where
  toFun u := join I u 0
  map_add' u v := by
    funext i
    simp only [Pi.add_apply,join_at]
    split <;> simp
  map_smul' t u := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply,join_at]
    split <;> simp

omit [Fintype ι] in
lemma fill_at (x : InPatch I) (i : Subtype I) :
    fill I x i.val = x i := by simp [fill,join_at,i.property]

omit [Fintype ι] in
lemma fill_injective : Function.Injective (fill I) := by
  intro x y h
  funext i
  rw [←fill_at I x i,←fill_at I y i,h]

def form : InPatch I →ₗ[ℝ] Module.Dual ℝ (InPatch I) :=
  (fill I).dualMap.comp (B.action.comp (fill I))

lemma form_apply (x y : InPatch I) : form B I x y = B.polar (fill I x) (fill I y) := rfl

lemma form_symm (x y : InPatch I) : form B I x y = form B I y x := B.polar_symm _ _

lemma form_diag (x : InPatch I) : form B I x x = B.q (fill I x) := B.polar_diag _

lemma form_bijective (h : B.Grounded) : Function.Bijective (form B I) := by
  have hi : Function.Injective (form B I) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    have he : B.q (fill I x) = 0 := by rw [←form_diag,hx];rfl
    exact (B.q_pos h (fun hh => hne (fill_injective I (hh.trans (map_zero _).symm)))).ne' he
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hi⟩

def res (l : Module.Dual ℝ (InPatch I)) := Function.invFun (form B I) l

lemma res_eq (h : B.Grounded) (l : Module.Dual ℝ (InPatch I)) :
    form B I (res B I l) = l :=
  Function.rightInverse_invFun (form_bijective B I h).2 l

lemma res_symm (h : B.Grounded) (l m : Module.Dual ℝ (InPatch I)) :
    l (res B I m) = m (res B I l) := by
  calc
    _ = form B I (res B I l) (res B I m) := by rw [res_eq B I h]
    _ = _ := by rw [form_symm,res_eq B I h]

def var (l : Module.Dual ℝ (InPatch I)) := l (res B I l)

lemma var_q (h : B.Grounded) (l : Module.Dual ℝ (InPatch I)) :
    B.q (fill I (res B I l)) = var B I l := by rw [←form_diag,res_eq B I h,var]

lemma var_nn (h : B.Grounded) (l : Module.Dual ℝ (InPatch I)) :
    0 ≤ var B I l := (var_q B I h l) ▸ B.q_nonnegative h (fill I (res B I l))

lemma q_translate (h : B.Grounded) (l : Module.Dual ℝ (InPatch I)) (x : InPatch I) (t : ℝ) :
    B.q (fill I (x - t • res B I l)) =
      B.q (fill I x) - 2*t*l x + t^2*var B I l := by
  rw [←form_diag,map_sub (form B I),LinearMap.sub_apply,map_smul (form B I),
    LinearMap.smul_apply,res_eq B I h,map_sub,map_smul,map_sub,map_smul,
    form_symm B I x (res B I l),res_eq B I h,form_diag]
  simp only [smul_eq_mul,var]
  ring

lemma var_lb (h : B.Grounded) (l : Module.Dual ℝ (InPatch I)) (x : InPatch I) :
    2*l x - B.q (fill I x) ≤ var B I l := by
  have hp := B.q_nonnegative h (fill I (x - (1:ℝ) • res B I l))
  rw [q_translate B I h] at hp
  linarith

abbrev law := B.emptyAct.pinned I
lemma prob (h : B.Grounded) : IsProbabilityMeasure (law B I) := B.emptyAct.pinned_prob I h

lemma zero_density (x : InPatch I) :
    B.emptyAct.slice I 0 x = Real.exp (-(B.q (fill I x))/2) := by
  simp [RealBox.slice,RealBox.weight,emptyAct,phaseSum,fill,RealBox.q]
  ring

lemma mgf_eq (h : B.Grounded) (l : Module.Dual ℝ (InPatch I)) (t : ℝ) :
    mgf l (law B I) t = Real.exp (var B I l * t^2 / 2) := by
  have he (x : InPatch I) :
      B.emptyAct.slice I 0 x * Real.exp (t*l x) =
       Real.exp (var B I l * t^2 / 2) * B.emptyAct.slice I 0 (x - t • res B I l) := by
    rw [zero_density,zero_density,q_translate B I h,←Real.exp_add,←Real.exp_add]
    congr 1; ring
  rw [mgf,law,B.emptyAct.pinned_eval]
  simp_rw [he]
  rw [integral_const_mul,integral_sub_right_eq_self (B.emptyAct.slice I 0)]
  exact mul_div_cancel_right₀ _ (B.emptyAct.slice_pos I h 0).ne'

def sigma (h : B.Grounded) (l : Module.Dual ℝ (InPatch I)) : ℝ≥0 :=
  ⟨var B I l,var_nn B I h l⟩

lemma cmgf (h : B.Grounded) (l : Module.Dual ℝ (InPatch I)) :
    complexMGF l (law B I) = complexMGF id (gaussianReal 0 (sigma B I h l)) := by
  have := prob B I h
  have he : mgf l (law B I) = mgf id (gaussianReal 0 (sigma B I h l)) := by
    funext t
    rw [mgf_eq B I h, mgf_id_gaussianReal]
    simp [show (sigma B I h l:ℝ) = var B I l from rfl]
  funext z
  apply eqOn_complexMGF_of_mgf he
  change z.re ∈ interior (integrableExpSet l (law B I))
  rw [integrableExpSet_eq_of_mgf he,
    show integrableExpSet id (gaussianReal 0 (sigma B I h l)) = Set.univ from
      Set.eq_univ_of_forall (fun t => integrable_exp_mul_gaussianReal t),interior_univ]
  exact Set.mem_univ _

lemma char (h : B.Grounded) (l : Module.Dual ℝ (InPatch I)) :
    (∫ u,phase (l u) ∂law B I) = (Real.exp (-(var B I l)/2) : ℂ) := by
  change complexMGF l (law B I) Complex.I = _
  rw [cmgf B I h, complexMGF_id_gaussianReal, Complex.ofReal_exp, Complex.I_sq]
  simp [show (sigma B I h l:ℝ) = var B I l from rfl]

lemma second (h : B.Grounded) (l : Module.Dual ℝ (InPatch I)) :
    (∫ u,(l u)^2 ∂law B I) = var B I l := by
  have := prob B I h
  have hm := l.continuous_of_finiteDimensional.measurable.aemeasurable (μ := law B I)
  have he := Measure.ext_of_complexMGF_eq hm aemeasurable_id (cmgf B I h l)
  rw [Measure.map_id] at he
  have hw := variance_id_gaussianReal (μ:=0) (v:=sigma B I h l)
  rw [variance_eq_integral aemeasurable_id] at hw
  simp only [id_eq,integral_id_gaussianReal,sub_zero] at hw
  rw [←he,integral_map hm (by fun_prop)] at hw
  exact hw

end Debye.Tube
