import DBWindGap

/-! A uniform, finite losing factor suffices when auxiliary centre
springs are sent to zero. No Poisson summation or continuum limit on
the cut side is needed. -/
open MeasureTheory Finset
noncomputable section
open scoped Classical
namespace Debye.Pins.Winding
open RealBox

variable {ι κ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ] {I J S : Finset ι}
  {A B : RealBox ι} (W : Winding ι κ S)


def amplitude (x : ι → ℝ) := ∑ i,(x (W.point i))^2

def Spring (A : RealBox ι) (r : ℝ) :=
  ∀ (y : ι → ℝ) k,
    fibre A Sᶜ (y+W.offset k) * Real.exp (r*W.amplitude (y+W.offset k)) =
      fibre A Sᶜ y * Real.exp (r*W.amplitude y)

omit [Fintype ι] in
@[simp] lemma amplitude_zero : W.amplitude 0 = 0 := by simp [amplitude]

def alt (j : κ → Bool) (i : κ) : ℤ := if j i then 1 else 0

omit [Fintype ι] in
lemma round {v : S → ℝ} (hv : v ∈ W.chart) (k : κ → ℤ) :
    ∃ j, W.amplitude (W.offset (k+alt j)) ≤ W.amplitude (put S v + W.offset k) := by
  classical
  refine ⟨fun i => decide (k i < 0),sum_le_sum fun i _ => ?_⟩
  obtain ⟨hp,hq⟩ := hv i
  simp only [read,Pi.add_apply,put_mem v (W.point_in i),alt,decide_eq_true_eq,Int.cast_add]
  by_cases hi : k i < 0
  · have hm : (k i : ℝ) ≤ -1 := by exact_mod_cast (show k i ≤ -1 by omega)
    rw [ite_eq_left hi,Int.cast_one]
    rw [← neg_sq (2*Real.pi*((k i:ℝ)+1)),←neg_sq (_+2*Real.pi*(k i:ℝ))]
    apply pow_le_pow_left₀
    · linarith only [mul_le_mul_of_nonneg_left hm Real.two_pi_pos.le]
    · linarith only [hq]
  rw [ite_eq_right hi,Int.cast_zero,add_zero]
  have hn : 0 ≤ (k i : ℝ) := by exact_mod_cast le_of_not_gt hi
  exact pow_le_pow_left₀ (mul_nonneg Real.two_pi_pos.le hn)
    (le_add_of_nonneg_left hp.le) _

omit [Fintype ι] in
lemma amplitude_max {v : S → ℝ} (hv : v ∈ W.chart) {r : ℝ} (hr' : r ≤ 1) :
    Real.exp (r*W.amplitude (put S v)) ≤ Real.exp ((2*Real.pi)^2) ^ Fintype.card κ := by
  rw [←Real.exp_nat_mul,Real.exp_le_exp]
  apply (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) hr').trans
  rw [←card_univ,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro i _
  rw [put_mem v (W.point_in i)]
  exact pow_le_pow_left₀ (hv i).1.le (hv i).2 _

lemma alt_sum (h : A.Grounded) (ha : ∀ i,0 ≤ A.activity i) :
    HasSum (fun k => ∑ j : κ → Bool, fibre A Sᶜ (W.offset (k + alt j)))
      ((2:ℝ)^Fintype.card κ * W.mass A Sᶜ 0) := by
  classical
  have hh (u : Finset (κ → Bool)) :
      HasSum (fun k => ∑ j ∈ u,fibre A Sᶜ (W.offset (k+alt j)))
        (∑ _j ∈ u,W.mass A Sᶜ 0) := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert j u hj ih =>
      have hp := (Equiv.addRight (alt j)).hasSum_iff.mpr (W.series h ha disjoint_compl_left 0)
      simpa only [sum_insert hj,Function.comp_apply,Equiv.coe_addRight,zero_add] using hp.add ih
  simpa [sum_const,nsmul_eq_mul,Fintype.card_fun] using hh univ

end Debye.Pins.Winding

