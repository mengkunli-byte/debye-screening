import DBOnBridge
/-! Finite rectangular slits add singular rows, not new exponents. -/

open Finset Real
noncomputable section
namespace Debye.Slits
open Grid Onsager Shell
variable {n k : ℕ} {q : ℝ}

variable {ℓ : ℕ} {L : Finset (Fin n)}

def rail (L : Finset (Fin n)) (q : ℝ) (x : Fin n) :=
  Onsager.side q x + ∑ i ∈ L,axis q i.val x

def rims (L : Finset (Fin n)) (q : ℝ) (x : Site n) :=
  rail L q x.1 + rail L q x.2

def costR (q : ℝ) (ℓ : ℕ) :=
  2*(1+(2+ℓ)*cost q) + (cost q)^2 + 2*(1+(2+ℓ)*cost q)*cost q

lemma cost_le (he : q < 1) : rowCost q ≤ costR q ℓ := by
  have hh := co_pos he
  unfold rowCost costR
  nlinarith only [show 0 ≤ (ℓ:ℝ)*cost q by positivity,
    show 0 ≤ (ℓ:ℝ)*cost q^2 by positivity]

lemma rail_side (L : Finset (Fin n)) (q : ℝ) (x : Fin n) :
    Onsager.side q x ≤ rail L q x :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => axis_nonneg _ _ _)

lemma rail_nn (L : Finset (Fin n)) (q : ℝ) (x : Fin n) : 0 ≤ rail L q x :=
  (side_nonneg q _).trans (rail_side L q x)

lemma walls_le (L : Finset (Fin n)) (q : ℝ) (x : Site n) :
    walls q x ≤ rims L q x :=
  add_le_add (rail_side _ _ _) (rail_side _ _ _)

lemma rail_sum (hq : 0 ≤ q) (he : q < 1) (hn : 0 < n) (hL : L.card ≤ ℓ) :
    ∑ x : Fin n, rail L q x ≤ (1+(2+ℓ)*cost q)*n := by
  unfold rail
  rw [sum_add_distrib,sum_comm (s:=univ) (t:=L)]
  have h := sum_le_sum (s:=L) (fun i _ => axis_sum hq he _ i.isLt)
  rw [sum_const,nsmul_eq_mul] at h
  have hh := co_pos he
  linarith only [side_sum hq he hn,h,
    mul_le_mul_of_nonneg_right (show (L.card:ℝ) ≤ ℓ by exact_mod_cast hL)
      (show 0 ≤ cost q * n by positivity)]

lemma bw (hL : L.card ≤ ℓ) (hq : 0 ≤ q) (he : q < 1) (hn : 0 < n) :
    (∑ x : Site n, siteMass x * rims L q x) ≤ costR q ℓ := by
  have hh := co_pos he
  have hg : 0 ≤ (ℓ:ℝ)*cost q^2 := by positivity
  have ha := rail_sum hq he hn hL
  have h1 : (∑ _x : Fin n, (1:ℝ)) ≤ (1:ℝ) * n := by simp
  have ht := add_le_add (two_sum (rail_nn L q) (fun _ => zero_le_one) hn ha h1)
      (two_sum (fun _ => zero_le_one) (rail_nn L q) hn h1 ha)
  simp only [rims,mul_add,sum_add_distrib]
  simp only [mul_one,one_mul] at ht
  refine ht.trans ?_
  unfold costR
  nlinarith [sq_nonneg (cost q)]

lemma Kbw (hL : L.card ≤ ℓ) (hq : 0 ≤ q) (he : q < 1) (hn : 0 < n) (x : Site n) :
    (∑ y, siteMass y * (rims L q y * kernel q x y)) ≤ costR q ℓ := by
  have hh := co_pos he
  have hg : 0 ≤ (ℓ:ℝ)*cost q^2 := by positivity
  have ht := add_le_add (two_sum (rail_nn L q) (axis_nonneg q _) hn
    (rail_sum hq he hn hL) (axis_sum hq he _ x.2.isLt))
    (two_sum (axis_nonneg q _) (rail_nn L q) hn (axis_sum hq he _ x.1.isLt)
      (rail_sum hq he hn hL))
  rw [← sum_add_distrib] at ht
  refine le_trans ?_ (ht.trans ?_)
  · apply sum_le_sum
    intro y _
    rw [← mul_add,rims,add_mul,mul_comm _ (rail L q y.2)]
    apply mul_le_mul_of_nonneg_left _ (mass_nonneg _)
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) (rail_nn _ _ _))
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (rail_nn _ _ _))
  · unfold costR
    nlinarith


theorem rows (hL : L.card ≤ ℓ) (hq : 0 ≤ q) (he : q < 1) (hn : 0 < n) :
    Rows (siteMass (n:=n)) (rims L q) (kernel q) (costR q ℓ) :=
  ⟨mass_nonneg,normalized hn,fun i => (wall_ge _ _).trans (walls_le _ _ i),
    kernel_nonneg q,kernel_symmetric q,(rowCost_pos he).le.trans (cost_le he),
    bw hL hq he hn,fun i => (Kbound hq he hn i).trans (cost_le he), Kbw hL hq he hn⟩

end Debye.Slits
