import DBMassHigh
/-! Normalized Gram rows used to test angular order. -/
noncomputable section
open MeasureTheory Real Finset
namespace Debye.Mass
open RealBox Grid
variable {n : ℕ} {d h U L r : ℝ}

def gram (d h : ℝ) (j k : Site n) := ∑ i,G d h i j * G d h i k
def tile (d h U : ℝ) (j k : Site n) := gram d h j k / U

structure Sized (n : ℕ) (d h U L : ℝ) : Prop where
  pos : 0 < U
  cap : ∀ i j : Site n, gram d h i j ≤ U
  mass : ∀ i : Site n, ∑ j, tile d h U i j = L

lemma gram_nn (hd : 0 < d) (hh : 0 < h) (j k : Site n) :
    0 ≤ gram d h j k :=
  sum_nonneg fun _ _ => mul_nonneg (aux_nn hd hh _ _) (aux_nn hd hh _ _)

lemma gram_sym (d h : ℝ) (i j : Site n) : gram d h i j = gram d h j i :=
  sum_congr rfl (fun _ _ => mul_comm _ _)

lemma Sized.col (hs : Sized n d h U L) (j : Site n) : ∑ i,tile d h U i j = L := by
  rw [←hs.mass j]
  exact sum_congr rfl (fun i _ => congrArg (· / U) (gram_sym d h i j))

lemma Sized.trace (hs : Sized n d h U L) : gain n d h ≤ n^2*U := by
  unfold gain
  rw [sum_comm]
  have h : (∑ j : Site n,(∑ i,G d h i j ^ 2)) ≤ ∑ _j : Site n,U := by
    apply sum_le_sum
    intro j _
    simpa only [gram,sq] using hs.cap j j
  simpa only [sum_const,card_univ,site_card,nsmul_eq_mul,Nat.cast_pow] using h

lemma Sized.row (hs : Sized n d h U L) (hd : 0 < d) (hh : 0 < h) (j : Site n) :
    0 ≤ tile d h U j ∧ ∀ k,tile d h U j k ≤ 1 :=
  ⟨fun k => div_nonneg (gram_nn hd hh j k) hs.pos.le,fun k =>
    (div_le_iff₀ hs.pos).mpr (by rw [one_mul]; exact hs.cap j k)⟩

lemma sized_of (hd : 0 < d) (hh : 0 < h) (hr : 0 < r) (hn : r ≤ n)
    (hrel : h*r^2 = stiffness d) (hu : 0 < U) (hup : 9 ≤ h^2*r^2*U)
    (hl : h^2*U*L=1) : Sized n d h U L := by
  have he (j : Site n) : (∑ i,G d h i j ^2) ≤ U := by
    have hh' : (∑ i,G d h j i ^ 2) ≤ U :=
      le_of_mul_le_mul_left ((aux_square hd hh hr hn hrel j).trans hup) (by positivity)
    exact le_trans (sum_le_sum (fun i _ => le_of_eq (congrArg (· ^ 2)
      (green_symm _ (aux_ground hd hh) i j)))) hh'
  refine ⟨hu,?_,?_⟩
  · intro i j
    have hh' : 2 * gram d h i j ≤ (∑ k,G d h k i ^2) + ∑ k,G d h k j ^2 := by
      rw [gram,mul_sum,←sum_add_distrib]
      exact sum_le_sum fun k _ => by nlinarith [sq_nonneg (G d h k i - G d h k j)]
    linarith only [he i,he j,hh']
  intro i
  simp only [tile,←sum_div]
  rw [div_eq_iff hu.ne']
  apply mul_left_cancel₀ (pow_ne_zero 2 hh.ne')
  rw [show h^2 * (L*U) = 1 by linarith only [hl]]
  simp only [gram]
  rw [sum_comm]
  have hs (j : Site n) : h * (∑ k,G d h j k) = 1 := aux_row hd hh j
  rw [sq,mul_assoc,mul_sum]
  have h1 (j : Site n) : h * (∑ k,G d h j i * G d h j k) = G d h i j := by
    rw [←mul_sum,mul_left_comm,hs,mul_one]
    exact green_symm _ (aux_ground hd hh) _ _
  simp_rw [h1]
  exact hs i

end Debye.Mass
