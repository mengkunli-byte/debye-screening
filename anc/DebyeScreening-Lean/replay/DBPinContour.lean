import DBPinPiece

/-!
A contour is a group of consecutive insertions. Piece normalizers
need not factor; the four corner values of the refined partition
table are the only compatibility required.
-/
open Finset MeasureTheory
noncomputable section
namespace Debye.Pins

variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {C : ι → ι → ℝ}
  {Z : ℕ → ℕ → ℝ} {i j : ℕ}

def Averaged (Y : ℕ → ℕ → ℝ) (r s : ℕ) (a b : ι → ℝ) (C : ι → ι → ℝ) : Prop :=
  ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ ∃ (u : Fin k → ι → ℝ) (v : Fin l → ι → ℝ),
    (∀ t, 0 ≤ u t) ∧ (∀ t, 0 ≤ v t) ∧
    (∀ x,(∑ t,u t x) ≤ (k:ℝ) * a x) ∧
    (∀ x,(∑ t,v t x) ≤ (l:ℝ) * b x) ∧
    ∀ w z, Insertion Y r s (u w) (v z) C

lemma Averaged.pay (h : Averaged Z i j a b C) (hc : ∀ x y,0 ≤ C x y) :
    inc Z i j ≤ tally a b C := by
  obtain ⟨k,l,hk,hl,u,v,hu,hv,ha,hb,h⟩ := h
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have : Nonempty (Fin l) := ⟨⟨0,hl⟩⟩
  exact average u v hu hv hc (by simpa using ha) (by simpa using hb) h

def Contours (Z : ℕ → ℕ → ℝ) (i j : ℕ) (a b : ι → ℝ) (C : ι → ι → ℝ) : Prop :=
  ∃ (k l : ℕ) (Y : ℕ → ℕ → ℝ) (u v : ℕ → ι → ℝ),
    Y 0 0 = Z i j ∧ Y k 0 = Z (i+1) j ∧
    Y 0 l = Z i (j+1) ∧ Y k l = Z (i+1) (j+1) ∧
    (∀ r < k, 0 ≤ u r) ∧ (∀ s < l, 0 ≤ v s) ∧
    (∀ x,(∑ r ∈ range k,u r x) ≤ a x) ∧
    (∀ y,(∑ s ∈ range l,v s y) ≤ b y) ∧
    ∀ r < k, ∀ s < l, Averaged Y r s (u r) (v s) C

lemma merge (k l : ℕ) (u v : ℕ → ι → ℝ) :
    (∑ r ∈ range k, ∑ s ∈ range l, tally (u r) (v s) C) =
      tally (fun x => ∑ r ∈ range k,u r x) (fun y => ∑ s ∈ range l,v s y) C := by
  rw [←sum_product (f:=fun z : ℕ × ℕ => tally (u z.1) (v z.2) C)]
  unfold tally
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_product]
  simp only [←mul_sum,←sum_mul]

theorem Contours.pay (h : Contours Z i j a b C) (hc : ∀ x y,0 ≤ C x y) :
    inc Z i j ≤ tally a b C := by
  obtain ⟨k,l,Y,u,v,h₀,h₁,h₂,h₃,hu,hv,ha,hb,h⟩ := h
  have hz := pin_bound Y (fun r s => tally (u r) (v s) C) k l
    (fun r hr s hs => (h r hr s hs).pay hc)
  rw [h₀,h₁,h₂,h₃,merge] at hz
  exact hz.trans (tally_mono
    (fun x => sum_nonneg fun r hr => hu r (mem_range.mp hr) x)
    (fun y => sum_nonneg fun s hs => hv s (mem_range.mp hs) y) ha hb hc)

def Entry (Z : ℕ → ℕ → ℝ) (K : ℝ) : Prop :=
  ∃ x y : ℝ, 0 < x ∧ 0 < y ∧
    0 < Z 0 0 ∧ x * Z 0 0 ≤ Z 1 0 ∧ y * Z 0 0 ≤ Z 0 1 ∧
    0 < Z 1 1 ∧ Z 1 1 ≤ Real.exp K * x * y * Z 0 0

lemma Entry.pay {K : ℝ} (h : Entry Z K) : inc Z 0 0 ≤ K := by
  obtain ⟨x,y,hx,hy,hz,h₁,h₂,h₃,h₄⟩ := h
  have h₅ := Real.log_le_log (mul_pos hx hz) h₁
  have h₆ := Real.log_le_log (mul_pos hy hz) h₂
  have h₇ := Real.log_le_log h₃ h₄
  rw [Real.log_mul hx.ne' hz.ne'] at h₅
  rw [Real.log_mul hy.ne' hz.ne'] at h₆
  rw [Real.log_mul (by positivity) hz.ne',Real.log_mul (by positivity) hy.ne',
    Real.log_mul (by positivity) hx.ne',Real.log_exp] at h₇
  unfold inc
  norm_num only [Nat.zero_add]
  linarith only [h₅,h₆,h₇]

end Debye.Pins
