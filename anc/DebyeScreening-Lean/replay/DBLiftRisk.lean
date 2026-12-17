import DBLiftWeight
import DBLiftIncr

/-! Centered risk of the global lift on a finite grid. Only local multiplicity,
one-step bounded displacement, the patch property and simultaneous load
bounds enter. No assumption of independence of the integer errors is made. -/
noncomputable section
open Finset MeasureTheory ProbabilityTheory Filter
namespace Debye.Lift
open Grid Shell
variable {k n m : ℕ} {b : Site n} {a σ : ℝ} {hd : 0 < a}
variable {d : Heights n → Data k} {B : ℝ} {p : Site k → Site n}

def riskCost : ℝ := 400*(6432*8*congestion 6)

lemma riskCost_pos : 0 < riskCost := by norm_num [riskCost,congestion]

theorem WitnessMoment.risk (h : WitnessMoment (waveGaussian b hd σ) d B)
    (hσ : 0 ≤ σ) (hB : 300000 ≤ B) (hm : 0 < m)
    (hp : ∀ l : ℕ, 0 < l → Multiplicity p (m*l) (congestion l))
    (hs : ∀ e ∈ bonds k,shellIdx (p e.1) (p e.2) ≤ m)
    (hd' : Measurable d)
    (hl : ∀ e ∈ bonds k, InPatch (p e.1) (4*m) (fun x => (d x e:ℝ)))
    (v : Heights k) :
    (∫ x, (∑ i, v i * ((R (d x) i:ℝ) - ∫ y,(R (d y) i : ℝ) ∂waveGaussian b hd σ))^2
      ∂waveGaussian b hd σ) ≤ riskCost * ∑ i, v i ^ 2 := by
  let μ := waveGaussian b hd σ
  have : IsGaussian μ := wave_gaussian b hd hσ
  let F (l : ℕ) (i : Site k) (x : Heights n) := v i * increment (d x) i l
  let G (l : ℕ) (x : Heights n) := ∑ i,(F l i x - ∫ y, F l i y ∂μ)
  have hf (l i) : Measurable (F l i) :=
    (measurable_of_countable (fun y : Data k => v i * increment y i l)).comp hd'
  have hi (l i) : MemLp (F l i) 2 μ := (h.incr hd' hB i l).1.const_mul (v i)
  have hg (l) : Integrable (fun x => (G l x)^2) μ :=
    (memLp_finsetSum univ (f:=fun i x => F l i x - ∫ y, F l i y ∂μ)
      (p:=2) (fun i _ => (hi l i).sub (memLp_const _))).integrable_sq
  have he (x) : ∑ l ∈ range k,G l x =
      ∑ i,v i * ((R (d x) i:ℝ) - ∫ y,(R (d y) i:ℝ) ∂μ) := by
    unfold G
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have hu (y) : ∑ l ∈ range k,F l i y = v i * (R (d y) i:ℝ) := by
      rw [←increments_sum,mul_sum]
    rw [sum_sub_distrib,hu,←integral_finsetSum (range k)
      (f:=fun l y => F l i y) (fun l _ => (hi l i).integrable (by norm_num))]
    simp_rw [hu]
    rw [integral_const_mul,mul_sub]
  have hb (l) : (∫ x,(G l x)^2 ∂μ) ≤
      (6432*8*congestion 6*(∑ i,v i^2)) * (decay l)^2 := by
    have hh := (hp (2*l+6) (by omega)).variance (by unfold congestion; positivity)
      (by positivity) b hd hσ (f:=F l) (fun i => patch_increment hs hl i l (v i)) (hf l) (hi l)
    have hw (i) : (∫ x,(F l i x)^2 ∂μ) ≤ (v i)^2*(8*Real.exp (-(l:ℝ))) := by
      simp only [F,mul_pow]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h.incr hd' hB i l).2 (sq_nonneg _)
    refine le_trans hh ?_
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hw i))
      (by unfold congestion; positivity)) ?_
    rw [←sum_mul]
    have ha := mul_le_mul_of_nonneg_right (scale_cost l)
      (sum_nonneg (s:=univ) (fun i _ => sq_nonneg (v i)))
    linarith only [ha]
  change (∫ x,(∑ i,v i*((R (d x) i:ℝ)-∫ y,(R (d y) i:ℝ) ∂μ))^2 ∂μ) ≤ _
  simp_rw [←he]
  unfold riskCost
  rw [mul_assoc 400]
  exact layer_total μ k G (by unfold congestion; positivity) hg hb

end Debye.Lift
#print axioms Debye.Lift.WitnessMoment.risk
