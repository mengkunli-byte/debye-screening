import DBRatioArrow
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid
open Onsager Poisson
variable {n : ℕ} {d q bK a C H L : ℝ}
  {B p : Site n → ℝ} {K : Site n → Site n → ℝ} {o : Plane}
  {ρ : Measure (Heights n)} [IsProbabilityMeasure ρ]

def pointLoad (v i : Site n) := (n:ℝ) / (1+Poisson.dist (node i) (node v))

lemma cast_dist (i j : ℕ) : (Nat.dist i j:ℝ) = |(i:ℝ)-j| := by
  unfold Nat.dist
  rcases le_total i j with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonpos
      (sub_nonpos.mpr (by exact_mod_cast h)),neg_sub]
  rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg
    (sub_nonneg.mpr (by exact_mod_cast h))]

lemma pointLoad_one (v i : Site n) : 1 ≤ pointLoad v i := by
  have ht := dist_nn (node i) (node v)
  rw [pointLoad,le_div_iff₀ (by positivity),one_mul,Poisson.dist,node,node]
  push_cast
  have h (x y : Fin n) : |(x.val:ℝ)-y.val| ≤ n-1 := by
    rw [← cast_dist,le_sub_iff_add_le]
    have : Nat.dist x.val y.val + 1 ≤ n := by unfold Nat.dist;omega
    exact_mod_cast this
  linarith only [max_le (h i.1 v.1) (h i.2 v.2)]

lemma pointLoad_pow (hq : 0 ≤ q) (v i : Site n) :
    (pointLoad v i)^q = kernel q v i := by
  have H (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
      ((n:ℝ) / (1+y))^q ≤ ((n:ℝ) / (1+x))^q :=
    Real.rpow_le_rpow (by have := hx.trans hxy;positivity)
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (add_le_add_right hxy _)) hq
  simp only [pointLoad,Poisson.dist,node,kernel,axis,unitPower,cast_dist,
    Int.cast_natCast,abs_sub_comm ((v.1.val):ℝ),abs_sub_comm ((v.2.val):ℝ),add_comm _ (1:ℝ)]
  rcases le_total |(i.1.val:ℝ)-v.1.val| |(i.2.val:ℝ)-v.2.val| with h|h
  · rw [max_eq_right h,min_eq_right (H _ _ (abs_nonneg _) h)]
  rw [max_eq_left h,min_eq_left (H _ _ (abs_nonneg _) h)]

lemma pair_terms (h : Rows p B K C) (v : Site n) (W : Site n → ℝ)
    (hd : 0 < d) (hq : d < q) (hu : 1+d ≤ q+q)
    (hw : ∀ i,1 ≤ W i) (he : ∀ i,W i^q = K v i) (_hL : 0 ≤ L) :
    (∑ j : Fin 2 → Site n,(∏ i,L * W (j i) * p (j i)) * (majorant B K j)^(d/q)) ≤
      L^2 * (8*C^2) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.pair_weighted v W hd hq hu hw he) (sq_nonneg L))
  let G (r : Site n × Site n) := L^2 * (p r.1*p r.2 * ((W r.1*W r.2) *
      ((B r.1+K r.1 r.2)*(K r.1 r.2+B r.2))^(d/q)))
  have g : (∑ r, G r) = L^2 *
      ∑ i,∑ j,p i*p j*((W i*W j)*((B i+K i j)*(K i j+B j))^(d/q)) := by
    rw [Fintype.sum_prod_type]
    simp only [G,←mul_sum]
  rw [←g]
  apply le_of_eq
  apply Fintype.sum_equiv (finTwoArrowEquiv _)
  intro j
  change _ = G (j 0,j 1)
  simp only [G,Fin.prod_univ_two,majorant,Fin.sum_univ_two,arrow,↓reduceIte,
    Fin.zero_ne_one,show (1:Fin 2) ≠ 0 by decide]
  rw [h.Ksym (j 1) (j 0)]
  ring

theorem point_wave (hd : 0 < d) (hq : d < q) (hu : 1+d ≤ q+q)
    (he : q < 1) (hn : 0 < n) (ha : 0 < a) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hb : BareMajorant ρ o a d bK (walls q) (kernel q) H (d/q))
    (b : Site n → ℂ) (v : Site n)
    (hle : ∀ i,‖b i‖ ≤ amplitude d bK a * (L * pointLoad v i * siteMass i)) :
    SqBound ρ (fun x => ‖wave b x‖) (H * L * (3*rowCost q)) := by
  have hq0 := (hd.trans hq).le
  have hh := mesh_rows hq0 he hn
  have hc := rowCost_pos he
  refine ⟨by positivity,(memLp_two_iff_integrable_sq
    (wave_cont b).norm.aestronglyMeasurable).2 (wave_int b 2),?_⟩
  apply (wave_moment ha hh hb b (fun i => L * pointLoad v i)
    (fun i => mul_nonneg hL (zero_le_one.trans (pointLoad_one _ _))) hle 1).trans
  apply (mul_le_mul_of_nonneg_left (pair_terms hh v (pointLoad v) hd hq hu
    (pointLoad_one v) (pointLoad_pow hq0 v) hL) (by positivity : 0 ≤ H^(1+1))).trans
  change H^2*(L^2*(8*rowCost q^2)) ≤ _
  linarith only [sq_nonneg (H*L*rowCost q)]

end Debye.Grid
