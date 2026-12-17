import DBRatioOpen
import DBMarked

/-! Monotonicity of the conditional random-cluster density and its
four-functions consequence. The zero odds of edges incident to zero
coordinates do not need to be cancelled. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.RealBox
variable {ι : Type} [Fintype ι] (B : RealBox ι)
    {r t : ι → ℝ} (S T : Finset (ι × ι))

omit [Fintype ι] in
lemma odds_product (h : B.Grounded) (hr : 0 ≤ r) (ht : r ≤ t) :
    ((∏ e ∈ S,B.odds r e) * ∏ e ∈ T,B.odds t e) ≤
    ((∏ e ∈ S ∩ T,B.odds r e) * ∏ e ∈ S ∪ T,B.odds t e) := by
  have he : S \ (S ∩ T) = S \ T := by ext; simp
  have hf : (S ∪ T) \ T = S \ T := by ext; simp; tauto
  rw [←prod_sdiff (inter_subset_left (s₁:=S) (s₂:=T)) (f:=B.odds r),
    ←prod_sdiff (subset_union_right (s₁:=S) (s₂:=T)) (f:=B.odds t),he,hf,mul_comm
      (∏ e ∈ S \ T,B.odds r e),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun e _ => B.odds_nonneg h.1.le hr e)
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod₀ (fun e _ => B.odds_nonneg h.1.le hr e) (fun e _ => B.odds_mono h.1.le hr ht e))
    (prod_nonneg fun e _ => B.odds_nonneg h.1.le (hr.trans ht) e)

def trimmed (r : ι → ℝ) (S : Finset (ι × ι)) :=
  if S ⊆ B.bonds then B.orbitBond S r else 0

lemma trim_pos (h : B.Grounded) (r : ι → ℝ) : 0 ≤ B.trimmed r := by
  intro s
  unfold trimmed
  split
  · exact B.orbitBond_nonneg _ h _
  · exact le_rfl

lemma trim_compare (h : B.Grounded) (hr : 0 ≤ r) (ht : r ≤ t) :
    B.trimmed r S * B.trimmed t T ≤ B.trimmed r (S ∩ T) * B.trimmed t (S ∪ T) := by
  by_cases hs : S ⊆ B.bonds
  · by_cases hs' : T ⊆ B.bonds
    · have hi := (inter_subset_left (s₁:=S) (s₂:=T)).trans hs
      have hu := union_subset hs hs'
      simp only [trimmed,ite_eq_left hs,ite_eq_left hs',ite_eq_left hi,ite_eq_left hu,
        B.orbitBond_eq S hr hs,B.orbitBond_eq T (hr.trans ht) hs',
        B.orbitBond_eq _ hr hi,B.orbitBond_eq _ (hr.trans ht) hu]
      have hp (r : ι → ℝ) : 0 ≤ B.allClosed r :=
        mul_nonneg (B.weight_pos r).le (B.bondProb_pos _ h r)
      have hn (r : ι → ℝ) (hr : 0 ≤ r) (S : Finset (ι × ι)) :
          0 ≤ (∏ e ∈ S, B.odds r e) :=
        prod_nonneg fun e _ => B.odds_nonneg h.1.le hr e
      have H := mul_le_mul (Spin.count_mtp S T) (B.odds_product S T h hr ht)
        (mul_nonneg (hn _ hr S) (hn _ (hr.trans ht) T))
        (mul_nonneg (Spin.count_nonneg _) (Spin.count_nonneg _))
      convert mul_le_mul_of_nonneg_left H (mul_nonneg (hp r) (hp t)) using 1 <;> ring
    rw [show B.trimmed t T = 0 by exact ite_eq_right hs',mul_zero]
    exact mul_nonneg (B.trim_pos h _ _) (B.trim_pos h _ _)
  rw [show B.trimmed r S = 0 by exact ite_eq_right hs,zero_mul]
  exact mul_nonneg (B.trim_pos h _ _) (B.trim_pos h _ _)

def parcel (F : Mark ι → ℝ) (r : ι → ℝ) :=
  ∑ S, B.trimmed r S * F (r,S)

lemma parcel_eq (F : Mark ι → ℝ) (r : ι → ℝ) :
    B.parcel F r = ∑ S ∈ B.bonds.powerset,B.orbitBond S r * F (r,S) := by
  have hs : (univ.filter fun S => S ⊆ B.bonds) = B.bonds.powerset := by ext; simp
  simp only [parcel,trimmed,ite_mul,zero_mul,←sum_filter,hs]

lemma parcel_one (r : ι → ℝ) : B.parcel 1 r = B.orbit r := by
  simp only [parcel_eq, Pi.one_apply,mul_one,orbitBond_sum]

lemma parcel_nonneg {F : Mark ι → ℝ} (h : B.Grounded) (hp : 0 ≤ F) (r : ι → ℝ) :
    0 ≤ B.parcel F r := sum_nonneg fun s _ => mul_nonneg (B.trim_pos h _ s) (hp _)

lemma parcel_cmp {F G : Mark ι → ℝ} (h : B.Grounded) (hr : 0 ≤ r) (ht : r ≤ t)
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hf : Monotone F) (hg : Monotone G) :
    B.parcel F r * B.parcel G t ≤ B.orbit r * B.parcel (F*G) t := by
  rw [←B.parcel_one]
  apply four_functions_theorem_univ
    (fun S => B.trimmed r S * F (r,S)) (fun S => B.trimmed t S * G (t,S))
    (fun S => B.trimmed r S * (1 : Mark ι → ℝ) (r,S))
    (fun S => B.trimmed t S * (F*G) (t,S))
    (fun s => mul_nonneg (B.trim_pos h _ s) (hF _)) (fun s => mul_nonneg (B.trim_pos h _ s) (hG _))
    (fun s => mul_nonneg (B.trim_pos h _ s) zero_le_one)
    (fun s => mul_nonneg (B.trim_pos h _ s) (mul_nonneg (hF _) (hG _)))
  intro S T
  simp only [Pi.one_apply, Pi.mul_apply, mul_one]
  rw [mul_mul_mul_comm,←mul_assoc (B.trimmed r _)]
  exact mul_le_mul (B.trim_compare S T h hr ht)
    (mul_le_mul (hf (show (r,S) ≤ (t,S ⊔ T) from ⟨ht,le_sup_left⟩))
      (hg (show (t,T) ≤ (t,S ⊔ T) from ⟨le_rfl,le_sup_right⟩)) (hG _) (hF _))
    (mul_nonneg (hF _) (hG _)) (mul_nonneg (B.trim_pos h _ _) (B.trim_pos h _ _))

lemma orbit_pos (x : ι → ℝ) : 0 < B.orbit x :=
  sum_pos (fun _ _ => B.weight_pos _) univ_nonempty

lemma parcel_sort {F G : Mark ι → ℝ} (h : B.Grounded) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hf : Monotone F) (hg : Monotone G) :
    B.parcel F r * B.parcel G t ≤ B.parcel (F*G) (r ⊔ t) * B.orbit (r ⊓ t) := by
  have hl := B.parcel_cmp (G:=1) h hr (show r ≤ r ⊔ t from le_sup_left) hF
    (fun _ => zero_le_one) hf monotone_const
  have hh := B.parcel_cmp (G:=1) h ht (show t ≤ r ⊔ t from le_sup_right) hG
    (fun _ => zero_le_one) hg monotone_const
  rw [B.parcel_one,mul_one] at hl hh
  have hp := B.parcel_cmp h (hr.trans le_sup_left : 0 ≤ r ⊔ t) le_rfl hF hG hf hg
  have h1 := mul_le_mul hl hh
    (mul_nonneg (B.parcel_nonneg h hG t) (B.orbit_pos _).le)
    (mul_nonneg (B.orbit_pos r).le (B.parcel_nonneg h hF _))
  have h2 := mul_le_mul (B.orbit_sort h.1.le hr ht) hp
    (mul_nonneg (B.parcel_nonneg h hF _) (B.parcel_nonneg h hG _))
    (mul_nonneg (B.orbit_pos _).le (B.orbit_pos _).le)
  rw [mul_mul_mul_comm (B.orbit r)] at h1
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (B.orbit_pos (r ⊔ t)))
  convert h1.trans h2 using 1 <;> ring

end Debye.RealBox
