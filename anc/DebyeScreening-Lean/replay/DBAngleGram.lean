import Mathlib.Analysis.Matrix.Order
import DBRatioKernel

/-! A two-copy order kernel with the Haar sector projected out *exactly*.
No divergent auxiliary Gaussian and no covariance inverse are needed. -/
open Matrix Finset RealInnerProductSpace
open scoped InnerProductSpace RealInnerProductSpace
noncomputable section
namespace Debye
namespace KernelPSD
variable {Ω : Type*} {K L : Ω → Ω → ℝ}

lemma matrix (h : KernelPSD K) (hs : ∀ x y, K x y = K y x)
    {n : ℕ} (x : Fin n → Ω) : (Matrix.of (fun i j => K (x i) (x j))).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,fun u => ?_⟩
  · exact Matrix.IsHermitian.ext fun i j => by simp [hs (x j) (x i)]
  simpa only [star_trivial, dotProduct, mulVec, of_apply, Finset.mul_sum,
    mul_assoc, mul_comm, mul_left_comm] using h n x u

lemma mul (h : KernelPSD K) (h' : KernelPSD L)
    (hs : ∀ x y, K x y = K y x) (hs' : ∀ x y, L x y = L y x) :
    KernelPSD (fun x y => K x y * L x y) := by
  intro n x c
  have hm := ((h.matrix hs x).hadamard (h'.matrix hs' x)).dotProduct_mulVec_nonneg c
  simpa only [star_trivial,dotProduct,mulVec,hadamard_apply, of_apply, Finset.mul_sum,
    mul_assoc, mul_comm, mul_left_comm] using hm

lemma exponential (h : KernelPSD K) (hs : ∀ x y, K x y = K y x) :
    KernelPSD (fun x y => Real.exp (K x y)) := by
  have hp (n : ℕ) : KernelPSD (fun x y => K x y ^ n) := by
    induction n with
    | zero => simpa only [pow_zero] using (one (Ω:=Ω))
    | succ n ih =>
      simp only [pow_succ]
      exact ih.mul h (fun x y => by rw [hs]) hs
  apply series (A:=fun n x y => (n.factorial:ℝ)⁻¹ * K x y ^ n)
  · exact fun n => (hp n).scale (by positivity)
  intro x y
  rw [Real.exp_eq_exp_ℝ]
  simpa only [div_eq_inv_mul] using NormedSpace.expSeries_div_hasSum_exp (K x y)

lemma indicator {α : Type*} [DecidableEq α] (q : Ω → α) :
    KernelPSD (fun x y => if q x = q y then 1 else 0) := by
  intro n x c
  let t := univ.image (fun i => q (x i))
  have hs (i j : Fin n) : (if q (x i) = q (x j) then (1:ℝ) else 0) =
      ∑ a ∈ t,(if a = q (x i) then (1:ℝ) else 0)*(if a = q (x j) then 1 else 0) := by
    have hj : q (x j) ∈ t := mem_image_of_mem _ (mem_univ j)
    simp [hj,eq_comm]
  simp_rw [hs, Finset.mul_sum]
  conv_rhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply sum_nonneg
  intro a ha
  simpa only [one_mul] using one.diag (fun u => if a = q u then (1:ℝ) else 0) n x c

end KernelPSD

namespace Angular
variable {Ω : Type*} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def Dominates (X : Ω → E) (Y : Ω → F) : Prop :=
  ∀ (n : ℕ) (x : Fin n → Ω) (c : Fin n → ℝ),
    ‖∑ i,c i • Y (x i)‖^2 ≤ ‖∑ i,c i • X (x i)‖^2

lemma gram (X : Ω → E) (Y : Ω → F) (h : Dominates X Y) :
    KernelPSD (fun x y => ⟪X x,X y⟫_ℝ - ⟪Y x,Y y⟫_ℝ) := by
  intro n x c
  have hg := sub_nonneg.mpr (h n x c)
  simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, ← sum_sub_distrib] at hg
  convert hg using 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [real_inner_comm (X (x i)),real_inner_comm (Y (x i))]
    ring

lemma damped (X : Ω → E) (Y : Ω → F) (h : Dominates X Y) :
    KernelPSD (fun x y => Real.exp (-(‖X x-X y‖^2 - ‖Y x-Y y‖^2)/8)) := by
  have h₁ := ((gram X Y h).scale (a:=1/4) (by norm_num)).exponential
    (fun x y => by rw [real_inner_comm (X x), real_inner_comm (Y x)])
  convert h₁.diag (fun x => Real.exp (-(‖X x‖^2 - ‖Y x‖^2)/8)) using 1
  funext x y
  rw [←Real.exp_add,←Real.exp_add,norm_sub_sq_real,norm_sub_sq_real]
  congr 1
  ring
end Angular
end Debye

namespace Debye.Angular
variable {Ω E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Positive definiteness after masking sectors and centering each sector.
The two images may lie in completely different Hilbert spaces. -/
theorem sectors (X : Ω → E) (Y : Ω → F) (q : Ω → ℤ) (r : Ω → Ω)
    (hr : ∀ x y, q x = q y → r x = r y)
    (hd : Dominates (fun x => X x - X (r x)) (fun x => Y x - Y (r x)))
    (mask : Ω → ℝ) :
    KernelPSD (fun x y => if q x = q y then
      (Real.exp (-(‖X x-X y‖^2)/8) * Real.exp (-(‖Y x+Y y‖^2)/8)) *
        (mask x*mask y) else 0) := by
  have hp := damped _ _ hd
  have hk := (KernelPSD.indicator q).mul hp
    (fun x y => by simp [eq_comm]) (fun x y => by rw [norm_sub_rev, norm_sub_rev (Y x - Y (r x))])
  convert (hk.diag (fun x => Real.exp (-(‖Y x‖^2)/4))).diag mask using 1
  funext x y
  by_cases he : q x = q y
  · simp only [he,ite_true,one_mul,hr x y he,sub_sub_sub_cancel_right]
    congr 1
    rw [←Real.exp_add,←Real.exp_add,←Real.exp_add,norm_sub_sq_real (Y x),norm_add_sq_real]
    congr 1
    ring
  · simp [he]

end Debye.Angular
