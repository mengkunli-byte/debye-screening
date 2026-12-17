import DBMassGram
import DBMassPair

/-! Resolvent trace: a smooth contraction of the first two Fourier modes. -/
noncomputable section
open MeasureTheory Real Finset
namespace Debye.Mass
open RealBox Grid
variable {n : ℕ} {d h t s a b D U L : ℝ}

def tariff (μ : Measure (Heights n)) (a d h : ℝ) :=
  ∑ j,gram d h j j * spot μ a j

def rebate (μ : Measure (Heights n)) (a d h : ℝ) :=
  ∑ j,∑ k,gram d h j k * pair μ a sin j k

def fair (n : ℕ) (d h t : ℝ) := ∑ i : Site n,(auxBox n d t).q (G d h i)

lemma fair_order (hst : s ≤ t) (n : ℕ) (d h : ℝ) :
    fair n d h s ≤ fair n d h t := by
  apply sum_le_sum
  intro i _
  rw [←polar_diag,←polar_diag,polar_transfer d s t]
  apply le_add_of_nonneg_right
  apply mul_nonneg (sub_nonneg.mpr hst)
  exact sum_nonneg fun _ _ => mul_self_nonneg _

lemma rebate_eq (μ : Measure (Heights n)) [IsFiniteMeasure μ] (a d h : ℝ) :
    rebate μ a d h = ∑ i,∫ x,wave (fun _ => a) (G d h i) x ^ 2 ∂μ := by
  simp_rw [wave_pair]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j => ∑ k,G d h i j*G d h i k*pair μ a sin j k)]
  unfold rebate
  apply sum_congr rfl
  intro j _
  rw [sum_comm (f:=fun i k => G d h i j*G d h i k*pair μ a sin j k)]
  simp only [gram,sum_mul]

lemma trace_ward (hd : 0 < d) (ht : 0 < t) (a h : ℝ) (n : ℕ) :
    let μ := (box n d a t .N).law
    trace μ d h t = fair n d h t - tariff μ a d h + rebate μ a d h := by
  let B := box n d a t .N
  have hg : B.Grounded := grounded _ _ _ _ _ hd ht.le (Or.inr ht)
  have := B.prob hg
  have he : tariff B.law a d h = ∑ i, ∫ x,wave' (fun _ => a) (G d h i) x ∂B.law := by
    simp_rw [prime_spot]
    unfold tariff
    rw [sum_comm (f:=fun i j => G d h i j ^ 2 * spot B.law a j)]
    simp only [gram,sum_mul,sq]
  change trace B.law d h t = fair n d h t - tariff B.law a d h + rebate B.law a d h
  rw [he,rebate_eq,fair,← sum_sub_distrib,←sum_add_distrib]
  exact sum_congr rfl (fun i _ => ward B hg (G d h i))

lemma trace_bare (hd : 0 < d) (ht : 0 < t) (h : ℝ) (n : ℕ) :
    trace (box n d 0 t .N).law d h t = fair n d h t := by
  rw [trace_ward hd ht]
  simp [tariff,rebate,pair,spot]

lemma trace_dom (hd : 0 < d) (ht : 0 < t) (ha : 0 ≤ a) (h : ℝ) (n : ℕ) :
    trace (box n d a t .N).law d h t ≤ fair n d h t := by
  rw [←trace_bare hd ht]
  apply sum_le_sum
  intro i _
  let l := (auxBox n d t).action (G d h i)
  let w (j : Site n) := l ((Pi.basisFun ℝ (Site n)) j)
  have he (x : Heights n) : J d h t x i = fieldSum w x := by
    change l x = _
    have hw := (Pi.basisFun ℝ (Site n)).sum_repr x
    rw [←congrArg l hw,map_sum]
    simp only [w,fieldSum,map_smul,smul_eq_mul,Pi.basisFun_repr]
    exact sum_congr rfl (fun _ _ => mul_comm _ _)
  simp_rw [he]
  exact var_order hd ht ha w

lemma tariff_rough (hd : 0 < d) (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hb' : b ≤ 4*a) (hc : Stamp n d a t D) (hh : 0<h) :
    tariff (box n d b t .N).law b d h ≤ gain n d h * (4*D) := by
  unfold tariff gain
  rw [sum_comm (f:=fun (i j : Site n) => G d h i j ^2),sum_mul]
  apply sum_le_sum
  intro j _
  have h1 := hc.cap hd ht le_rfl ha (u:=fun _ => b) (fun _ => hb) (fun _ => hb') j
  have h2 := spot_nonneg hd ht (a:=1) (by norm_num) (u:=fun _ : Site n => b) (fun _ => hb) j
  have h3 : spot (box n d b t .N).law b j ≤ 4*D := by
    simp only [spot,tuned_const,integral_const_mul,one_mul] at h1 h2 ⊢
    exact (mul_le_mul_of_nonneg_right hb' h2).trans (by linarith only [h1])
  simpa only [gram,sq] using mul_le_mul_of_nonneg_left h3 (gram_nn hd hh j j)

end Debye.Mass
