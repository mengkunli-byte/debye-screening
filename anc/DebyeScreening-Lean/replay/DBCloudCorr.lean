import DBCloudFar
open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ComplexConjugate Classical
noncomputable section
namespace Debye.Recovery.Cloud
variable {m M J k h T : ℕ} {U V : Plane} {α e : ℝ}
  {X : Type} [MeasurableSpace X] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [BorelSpace X] {μ : Measure X} [IsGaussian μ] {F : Plane → StrongDual ℝ X}

/-! The real inner product on complex responses. -/

def blend {Y : Type} (k : ℕ) (A : Square k → Y → ℂ) (f : Y) :=
  ∑ i, uniformSquare k i • A i f

section
variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {A B : Square k → Y → ℂ}
  {Z W : Y → ℂ}

def corr (ν : Measure Y) (Z W : Y → ℂ) :=
  dot ν (fun f => (Z f).re) (fun f => (W f).re) +
  dot ν (fun f => (Z f).im) (fun f => (W f).im)

lemma corr_symm (ν : Measure Y) (Z W : Y → ℂ) : corr ν Z W = corr ν W Z := by
  rw [corr,corr,dot_comm,dot_comm ν (fun f=>(Z f).im)]

lemma blend_mem (hA : ∀ i, MemLp (A i) 2 ν) : MemLp (blend k A) 2 ν :=
  memLp_finsetSum _ fun i _ => (hA i).const_smul (uniformSquare k i)

lemma corr_left (hA : ∀ i, MemLp (A i) 2 ν) (hZ : MemLp Z 2 ν) :
    corr ν (blend k A) Z = av k (fun i=>corr ν (A i) Z) := by
  have hr : (fun f=>(blend k A f).re) = mix (uniformSquare k) (fun i f=>(A i f).re) := by
    funext f; simp [mix,blend,Complex.re_sum]
  have hi : (fun f=>(blend k A f).im) = mix (uniformSquare k) (fun i f=>(A i f).im) := by
    funext f; simp [mix,blend,Complex.im_sum]
  simp only [corr,hr,hi,av_add]
  exact congrArg₂ (fun x y:ℝ=>x+y)
    (dot_mix_left (uniformSquare k) (fun i=>(hA i).re) hZ.re)
    (dot_mix_left (uniformSquare k) (fun i=>(hA i).im) hZ.im)

lemma corr_blend (hA : ∀ i, MemLp (A i) 2 ν) (hB : ∀ i, MemLp (B i) 2 ν) :
    corr ν (blend k A) (blend k B) = av k (fun i=>av k (fun j=>corr ν (A i) (B j))) := by
  rw [corr_left hA (blend_mem hB)]
  unfold av
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [corr_symm,corr_left hB (hA i)]
  congr 1
  exact sum_congr rfl fun j _ => by dsimp only; rw [corr_symm]

lemma corr_int (hZ : MemLp Z 2 ν) (hW : MemLp W 2 ν) :
    corr ν Z W = ∫ f, (Z f * conj (W f)).re ∂ν := by
  have hr : Integrable (fun f => (Z f).re * (W f).re) ν := hZ.re.integrable_mul hW.re
  have hi : Integrable (fun f => (Z f).im * (W f).im) ν := hZ.im.integrable_mul hW.im
  simp only [corr,dot,Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add,
    integral_add hr hi]

lemma corr_self (hZ : MemLp Z 2 ν) :
    corr ν Z Z = ∫ f, ‖Z f‖^2 ∂ν := by
  rw [corr_int hZ hZ]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add,
    Complex.sq_norm,Complex.normSq_apply]

lemma corr_one [IsProbabilityMeasure ν] (hZ : MemLp Z 2 ν)
    (h1 : corr ν Z (fun _=>1) = 1) :
    (∫ f, ‖Z f-1‖^2 ∂ν) = corr ν Z Z - 1 := by
  have hi : MemLp (fun _ : Y=>(1:ℂ)) 2 ν := memLp_const _
  rw [corr_int hZ hi] at h1
  simp only [map_one, mul_one] at h1
  have hr : Integrable (fun f => (Z f).re) ν := hZ.re.integrable (by norm_num)
  have hw : Integrable (fun f => ‖Z f‖^2) ν := hZ.norm.integrable_sq
  have he (z : ℂ) : ‖z-1‖^2 = ‖z‖^2 - 2*z.re + 1 := by
    simp [Complex.sq_norm,Complex.normSq_apply]; ring
  simp only [he]
  have hj : Integrable (fun f=>‖Z f‖^2-2*(Z f).re) ν := hw.sub (hr.const_mul 2)
  rw [integral_add hj (integrable_const _),
    integral_sub hw (hr.const_mul _),integral_const_mul,h1,corr_self hZ,integral_const]
  simp
  ring
end

lemma phase_norm (x : ℝ) : ‖atPhase x‖ = 1 := Complex.norm_exp_ofReal_mul_I x
lemma phase_add (x y : ℝ) : atPhase (x+y) = atPhase x * atPhase y := by
  rw [atPhase,Complex.ofReal_add,add_mul,Complex.exp_add]; rfl
lemma phase_neg (x : ℝ) : atPhase (-x) = conj (atPhase x) := by
  simp [atPhase,←Complex.exp_conj]
lemma phase_sub (x y : ℝ) : atPhase (x-y) = atPhase x * conj (atPhase y) := by
  rw [sub_eq_add_neg,phase_add,phase_neg]

lemma phase_diff (x y : ℝ) : ‖atPhase x-atPhase y‖ ≤ 2*|x-y| := by
  by_cases hx : |x-y|≤1
  · rw [show atPhase x-atPhase y = (atPhase (x-y)-1)*atPhase y by
        rw [sub_mul, ←phase_add,sub_add_cancel,one_mul], norm_mul, phase_norm,mul_one]
    have hu : ‖((x-y:ℝ):ℂ)*Complex.I‖ = |x-y| := by rw [norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs]
    rw [←hu,atPhase]
    exact Complex.norm_exp_sub_one_le (by rw [hu]; exact hx)
  refine (norm_sub_le _ _).trans ?_
  rw [phase_norm,phase_norm]
  linarith
end Debye.Recovery.Cloud
