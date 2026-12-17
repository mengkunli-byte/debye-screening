import DBOnAxis
open Finset
noncomputable section
namespace Debye.Onsager
open Grid
variable {n : ℕ} {q : ℝ}

def siteMass (_ : Site n) := ((n : ℝ)^2)⁻¹

def kernel (q : ℝ) (x y : Site n) :=
  min (axis q x.1.val y.1) (axis q x.2.val y.2)

def side (q : ℝ) (x : Fin n) :=
  1 + axis q 0 x + axis q (n-1) x

def walls (q : ℝ) (x : Site n) := side q x.1 + side q x.2

def rowCost (q : ℝ) :=
  2*(1+2*cost q) + (cost q)^2 + 2*(1+2*cost q)*cost q

lemma co_pos (he : q < 1) : 0 < cost q :=
  div_pos (by norm_num) (sub_pos.mpr he)

lemma rowCost_pos (he : q < 1) : 0 < rowCost q := by
  have := co_pos he
  unfold rowCost; positivity

lemma side_sum (hq : 0 ≤ q) (he : q < 1) (hn : 0 < n) :
    ∑ x : Fin n, side q x ≤ (1+2*cost q)*n := by
  simp only [side,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one]
  linarith [axis_sum hq he _ hn,axis_sum hq he (n-1) (by omega : n-1<n)]

lemma side_nonneg (q : ℝ) (x : Fin n) : 0 ≤ side q x := by
  unfold side
  linarith [axis_nonneg q 0 x,axis_nonneg q (n-1) x]

lemma two_sum {u v : Fin n → ℝ} {U V : ℝ} (hu : ∀ x : Fin n, 0 ≤ u x) (hv : ∀ x : Fin n, 0 ≤ v x)
    (hn : 0 < n) (hU : ∑ x, u x ≤ U * n) (hV : ∑ x, v x ≤ V * n) :
    (∑ x : Site n, siteMass x * (u x.1 * v x.2)) ≤ U*V := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Fintype.sum_prod_type]
  simp only [siteMass,← mul_sum,← sum_mul]
  rw [inv_mul_le_iff₀ (by positivity)]
  have hu' := sum_nonneg (s:=univ) (fun i _ => hu i)
  have hv' := sum_nonneg (s:=univ) (fun i _ => hv i)
  exact (mul_le_mul hU hV hv' (hu'.trans hU)).trans_eq (by ring)

lemma mass_nonneg (x : Site n) : 0 ≤ siteMass x := by
  unfold siteMass; positivity

lemma kernel_symmetric (q : ℝ) (x y : Site n) : kernel q x y = kernel q y x := by
  simp only [kernel,axis]
  rw [Nat.dist_comm x.1.val y.1.val,Nat.dist_comm x.2.val y.2.val]

lemma normalized (hn : 0 < n) : ∑ x : Site n, siteMass x = 1 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  simp [siteMass,Site,sq]
  field_simp

lemma kernel_nonneg (q : ℝ) (x y : Site n) : 0 ≤ kernel q x y :=
  le_min (axis_nonneg q _ _) (axis_nonneg q _ _)

lemma wall_ge (q : ℝ) (x : Site n) : 1 ≤ walls q x := by
  unfold walls
  have : 1 ≤ side q x.1 := by
    unfold side
    linarith [axis_nonneg q 0 x.1,axis_nonneg q (n-1) x.1]
  exact this.trans (le_add_of_nonneg_right (side_nonneg _ _))

lemma Bbound (hq : 0 ≤ q) (he : q < 1) (hn : 0 < n) :
    (∑ x : Site n, siteMass x * walls q x) ≤ rowCost q := by
  have hh := co_pos he
  have ha := side_sum hq he hn
  have h1 : (∑ _x : Fin n, (1:ℝ)) ≤ (1:ℝ) * n := by simp
  have ht := add_le_add (two_sum (side_nonneg q) (fun _ => zero_le_one) hn ha h1)
      (two_sum (fun _ => zero_le_one) (side_nonneg q) hn h1 ha)
  simp only [walls,mul_add,sum_add_distrib]
  simp only [mul_one,one_mul] at ht
  refine ht.trans ?_
  unfold rowCost
  nlinarith [sq_nonneg (cost q)]

lemma Kbound (hq : 0 ≤ q) (he : q < 1) (hn : 0 < n) (x : Site n) :
    (∑ y, siteMass y * (kernel q x y)^2) ≤ rowCost q := by
  have hh := co_pos he
  have ht := two_sum (axis_nonneg q _) (axis_nonneg q _) hn
    (axis_sum hq he _ x.1.isLt) (axis_sum hq he _ x.2.isLt)
  refine le_trans ?_ (ht.trans ?_)
  · apply sum_le_sum
    intro y _
    rw [sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (min_le_left _ _) (min_le_right _ _)
      (kernel_nonneg _ _ _) (axis_nonneg _ _ _)) (mass_nonneg _)
  · unfold rowCost
    nlinarith

lemma KBbound (hq : 0 ≤ q) (he : q < 1) (hn : 0 < n) (x : Site n) :
    (∑ y, siteMass y * (walls q y * kernel q x y)) ≤ rowCost q := by
  have hh := co_pos he
  have ht := add_le_add (two_sum (side_nonneg q) (axis_nonneg q _) hn
    (side_sum hq he hn) (axis_sum hq he _ x.2.isLt))
    (two_sum (axis_nonneg q _) (side_nonneg q) hn (axis_sum hq he _ x.1.isLt)
      (side_sum hq he hn))
  rw [← sum_add_distrib] at ht
  refine le_trans ?_ (ht.trans ?_)
  · apply sum_le_sum
    intro y _
    rw [← mul_add,walls,add_mul,mul_comm _ (side q y.2)]
    apply mul_le_mul_of_nonneg_left _ (mass_nonneg _)
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) (side_nonneg _ _))
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (side_nonneg _ _))
  · unfold rowCost
    nlinarith

/-- This triple of constants is uniform all the way through the first
grid layer at a corner; the kernel and the wall may both be singular. -/
theorem mesh_rows (hq : 0 ≤ q) (he : q < 1) (hn : 0 < n) :
    Rows (siteMass (n:=n)) (walls q) (kernel q) (rowCost q) :=
  ⟨mass_nonneg,normalized hn,wall_ge q,kernel_nonneg q,kernel_symmetric q,(rowCost_pos he).le,
   Bbound hq he hn,Kbound hq he hn,KBbound hq he hn⟩

end Debye.Onsager
