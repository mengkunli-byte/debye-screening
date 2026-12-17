import DBRatioReadMarks
open MeasureTheory Filter Finset
noncomputable section
namespace Debye.Grid
open Onsager

variable {d q z bK a S : ℝ} {l k j n : ℕ} {Q R : Square} {s : Fin j}
    {P : SquareBlock (order Q j) k}

def markCost (d q bK S : ℝ) (n : ℕ) :=
  1 + ∑ i ∈ range (n+1), (i:ℝ)*|coeff (waveBudget d q bK S 1) (d/q) (2*(2*i))|

theorem markCost_one (d q bK S : ℝ) (n : ℕ) : 1 ≤ markCost d q bK S n :=
  le_add_of_nonneg_right (by positivity)

lemma product_max (x : Fin l → ℝ) (h : ∀ i,0 ≤ x i) :
    (∏ i,x i)^2 ^ 2 ≤ 1+∑ i,x i^(2*(2*l)) := by
  cases l with
  | zero => simp
  | succ l =>
    let i : Fin (l+1) := 0
    have hn : (univ : Finset (Fin (l+1))).Nonempty := ⟨i,mem_univ _⟩
    obtain ⟨r,hr,hm⟩ := exists_max_image univ x hn
    have hl := prod_le_prod₀ (s:=univ) (fun i _ => h i) hm
    rw [prod_const,card_univ,Fintype.card_fin] at hl
    apply (pow_le_pow_left₀ (prod_nonneg (fun i _ => h i)) hl (2^2 : ℕ)).trans
    rw [←pow_mul, show (l+1)*2^2 = 2*(2*(l+1)) by ring]
    exact (single_le_sum (fun i _ => pow_nonneg (h i) (2*(2*(l+1)))) hr).trans
      (le_add_of_nonneg_left zero_le_one)

theorem LocalBox.mark_cost (h : LocalBox k a S d q) (hl : l ≤ n)
    (b : Fin l → Site k → ℂ)
    (hb : ∀ i v, ‖b i v‖ ≤ amplitude d bK a * (1*a^2))
    {f : Heights k → ℝ} (hf : Measurable f)
    (he : ∀ x,|f x| ≤ ∏ i, ‖wave (b i) x‖) :
    SqBound (normalLaw k d) (fun x => f x ^ 2) ((markCost d q bK S n)^2) := by
  have := Grid_normal h.pos k
  let g (x : Heights k) := 1+∑ i,‖wave (b i) x‖^(2*(2*l))
  have hg : Integrable g (normalLaw k d) := (integrable_const _).add
    (integrable_finsetSum _ fun i _ => wave_int _ _)
  have hpt (x : Heights k) : (f x^2)^2 ≤ g x := by
    rw [←pow_mul,←show 2^2 = 2*2 by decide]
    refine le_trans ?_ (product_max (fun i => ‖wave (b i) x‖) (fun _ => norm_nonneg _))
    simpa only [show 2^2 = 4 by decide,←abs_pow,abs_of_nonneg (show 0 ≤ f x ^ 4 by positivity)]
      using pow_le_pow_left₀ (abs_nonneg _) (he x) 4
  have hi : Integrable (fun x => (f x^2)^2) (normalLaw k d) := hg.mono'
    ((hf.pow_const _).pow_const _).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hpt x)
  refine ⟨sq_nonneg _,(memLp_two_iff_integrable_sq
    (hf.pow_const _).aestronglyMeasurable).mpr hi,(integral_mono hi hg hpt).trans ?_⟩
  have hc := markCost_one d q bK S n
  apply le_trans _ ((le_self_pow₀ hc (by decide : 2 ≠ 0)).trans
    (le_self_pow₀ (one_le_pow₀ hc) (by decide : 2 ≠ 0)))
  unfold g markCost
  rw [integral_add (integrable_const _) (integrable_finsetSum _
    (fun i _ => wave_int _ _)),integral_const,probReal_univ,one_smul,integral_finsetSum _
      (fun i _ => wave_int _ _)]
  apply add_le_add_right
  apply le_trans _ (single_le_sum (f:=fun i : ℕ =>
    (i:ℝ)*|coeff (waveBudget d q bK S 1) (d/q) (2*(2*i))|)
    (fun i _ => by positivity) (mem_range.mpr (show l < n+1 by omega)))
  rw [show ∀ x:ℝ, (l:ℝ)*x = ∑ _ : Fin l,x from fun x => by simp]
  exact sum_le_sum fun i _ =>
    (h.wave_bound_even zero_le_one (hb i) (2*l)).trans (le_abs_self _)

theorem score_marks (hd : 0 < d) (hd1 : d < 1) (z bK : ℝ) :
    MarkScores d z bK := by
  intro n
  let q := (1+d)/2
  have hq : d < q := by unfold q;linarith
  have he : q < 1 := by unfold q;linarith
  let T (r : ℝ) := markCost d q bK (2*(r+3)) n
  have ht (r : ℝ) : 1 ≤ T r := markCost_one _ _ _ _ _
  refine ⟨overall d q bK z (1/2) (T (1/2)),overall_nonneg he
    (by norm_num) (zero_le_one.trans (ht _)),?_⟩
  intro R hr l hl u w hw i
  rw [←hr]
  filter_upwards [Square.large (‖R.center‖ + R.radius + 10)] with Q hQ
  filter_upwards [eventually_ge_atTop 8] with j hj
  intro s
  obtain ⟨P,h⟩ := panels Q R hj s hQ
  have hm := (component_meas (measurable_vertexProd u w) i).comp
    (sample_measurable (n:=order Q j) Q.center (mesh j) d bK)
  have hw' := Reads.marks (fun l => (hw l).1) u
  apply h.lip hd hq he (by unfold q;linarith) (ht R.radius) zero_le_one
    (component_local s.pos hw' i) hm
  intro x
  rw [mul_one]
  apply (h.local_box hd hq he).mark_cost hl (fun r => shiftedLeg Q P d bK (w r) x)
    (fun r => h.shifted_bound (hw r).2 x) (hm.comp (P.fill_cont d x).measurable)
  intro v
  exact (component_le i (vertexProd u w) _).trans_eq
    (h.product_eq u w (fun r => (hw r).1) x v)

end Debye.Grid
