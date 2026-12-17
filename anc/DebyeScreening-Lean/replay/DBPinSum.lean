import DBPinDraw

/-!
# The three uniformly bounded bills in the two-annulus estimate

The upper envelope for the susceptibility mass uses only sixth-order
integer-error suppression. The one last stride on each side represents
a complete contour; no contour length factor is to be inserted again.
-/
noncomputable section
open Finset
namespace Debye.Pins

def tail (i : ℕ) := 1/(((i:ℝ)+1)*(i+2))

lemma tail_pos (i : ℕ) : 0 < tail i := by unfold tail; positivity

lemma tail_sum (b : ℕ) : (∑ i ∈ range b, tail i) ≤ 1 := by
  let f := fun i : ℕ => 1/((i:ℝ)+1)
  have hs (i : ℕ) : tail i = f i - f (i+1) := by
    unfold tail f
    push_cast
    rw [show (i:ℝ)+1+1=i+2 by ring]
    field_simp
    ring
  simp_rw [hs]
  rw [sum_range_sub']
  unfold f
  simpa only [Nat.cast_zero,zero_add,div_one] using
    (sub_le_self (1:ℝ) (show 0 ≤ 1/((b:ℝ)+1) by positivity))

lemma sixth (i j : ℕ) : 1/(1+(i:ℝ)+j)^6 ≤ 4*(tail i*tail j) := by
  let t := 1+(i:ℝ)+j
  have ht : 1 ≤ t := by unfold t; linarith [Nat.cast_nonneg (α:=ℝ) i, Nat.cast_nonneg (α:=ℝ) j]
  have h1 (z : ℕ) (hz : (z:ℝ)+1 ≤ t) : ((z:ℝ)+1)*(z+2) ≤ 2*t^2 :=
    calc
      _ ≤ t*(2*t) := mul_le_mul hz (by linarith) (by positivity) (by linarith)
      _ = _ := by ring
  have hi := h1 i (by unfold t; linarith [Nat.cast_nonneg (α:=ℝ) j])
  have hj := h1 j (by unfold t; linarith [Nat.cast_nonneg (α:=ℝ) i])
  have h2 := mul_le_mul hi hj (by positivity) (by positivity)
  have h4 : 4*t^4 ≤ 4*t^6 := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide)) (by norm_num)
  have ht' : 0 < t := by linarith
  change 1/t^6 ≤ _
  unfold tail
  rw [div_mul_div_comm,one_mul,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  linarith

def total (C R : ℝ) (i j : ℕ) := C*(R^2+R^4/(1+(i:ℝ)+j)^6)
def first (C : ℝ) (i j : ℕ) := if i=0 then if j=0 then C else 0 else 0

def bill (A R C : ℝ) (b i j : ℕ) :=
  first C i j + price A R b i * price A R b j * total C R i j

def base (R : ℝ) (b i : ℕ) := stride R b i / R
def slip (R : ℝ) (b i : ℕ) := stride R b i * tail i

lemma stride_pos {R : ℝ} (hR : 0 < R) (b i : ℕ) : 0 < stride R b i := by
  unfold stride; split <;> positivity

lemma base_sum {b : ℕ} {R : ℝ} (hR : 0 < R) (hb : (b:ℝ) ≤ R) :
    (∑ i ∈ range (b+1), base R b i) ≤ 2 := by
  have hs (i : ℕ) (hi : i ∈ range b) : base R b i = 1/R := by
    simp [base,stride,(mem_range.mp hi).ne]
  rw [sum_range_succ,sum_congr rfl hs,sum_const,card_range,nsmul_eq_mul]
  simp only [base,stride,ite_true,div_self hR.ne',← mul_div_assoc,mul_one]
  linarith [(div_le_iff₀ hR).mpr (show (b:ℝ) ≤ 1*R by linarith)]

lemma slip_sum {b : ℕ} {R : ℝ} (hb : R ≤ ((b:ℝ)+1)^2) :
    (∑ i ∈ range (b+1), slip R b i) ≤ 2 := by
  have hs (i : ℕ) (hi : i ∈ range b) : slip R b i = tail i := by
    simp [slip,stride,(mem_range.mp hi).ne]
  rw [sum_range_succ,sum_congr rfl hs]
  have hlast : slip R b b ≤ 1 := by
    simp only [slip,stride,ite_true,tail,← mul_div_assoc,mul_one]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α:=ℝ) b]
  linarith [tail_sum b]

lemma sum_pairs (b : ℕ) (f : ℕ → ℝ) (h₀ : ∀ i, 0 ≤ f i)
    (h : ∑ i ∈ range (b+1), f i ≤ 2) :
    (∑ i ∈ range (b+1), ∑ j ∈ range (b+1), f i * f j) ≤ 4 := by
  simp_rw [← mul_sum]
  rw [← sum_mul]
  nlinarith [show 0 ≤ ∑ i ∈ range (b+1), f i from sum_nonneg (fun i _ => h₀ i)]

lemma bill_step {R C A : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (b i j : ℕ) :
    bill A R C b i j ≤ first C i j + C*A^2*
      (base R b i * base R b j + 4*(slip R b i * slip R b j)) := by
  unfold bill
  apply add_le_add_right
  have hb := mul_le_mul_of_nonneg_left (sixth i j)
    (show 0 ≤ C*A^2*stride R b i*stride R b j from
     mul_nonneg (mul_nonneg (by positivity) (stride_pos hR b i).le) (stride_pos hR b j).le)
  unfold price total base slip
  have he : A*stride R b i/R^2 * (A*stride R b j/R^2) *
       (C*(R^2+R^4/(1+(i:ℝ)+j)^6)) =
       C*A^2*(stride R b i/R*(stride R b j/R)) +
       C*A^2*stride R b i*stride R b j*(1/(1+(i:ℝ)+j)^6) := by
    field_simp
  rw [he]
  linarith

theorem bill_sum {R C A : ℝ} {b : ℕ} (hR : 0 < R) (hC : 0 ≤ C)
    (hb : (b:ℝ) ≤ R) (hb' : R ≤ ((b:ℝ)+1)^2) :
    (∑ i ∈ range (b+1), ∑ j ∈ range (b+1), bill A R C b i j) ≤ C+20*C*A^2 := by
  apply (sum_le_sum fun i _ => sum_le_sum fun j _ => bill_step (A:=A) hR hC b i j).trans
  have hbase := sum_pairs b (base R b)
    (fun i => div_nonneg (stride_pos hR b i).le hR.le) (base_sum hR hb)
  have hslip := sum_pairs b (slip R b)
    (fun i => mul_nonneg (stride_pos hR b i).le (tail_pos i).le) (slip_sum hb')
  have hfirst : (∑ i ∈ range (b+1), ∑ j ∈ range (b+1), first C i j) = C := by
    simp [first]
  simp_rw [sum_add_distrib,← mul_sum,sum_add_distrib,← mul_sum]
  rw [hfirst]
  simp_rw [← mul_sum] at hbase hslip
  linarith [mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ C*A^2),
    mul_le_mul_of_nonneg_left hslip (by positivity : 0 ≤ C*A^2)]

end Debye.Pins
