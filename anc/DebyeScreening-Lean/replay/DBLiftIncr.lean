import DBLiftPatch
/-! The squared increment cost decays exponentially, uniformly in grid size. -/
noncomputable section
open Finset MeasureTheory Filter
namespace Debye.Lift
open Grid
variable {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {d : Ω → Data k} {B : ℝ}

lemma WitnessMoment.error₂ (h : WitnessMoment μ d B) (hd : Measurable d)
    (hB : 300000 ≤ B) (i : Site k) (l : ℕ) :
    MemLp (fun x => (R (d x) i:ℝ) - Rl (d x) i l) 2 μ ∧
      (∫ x, ((R (d x) i:ℝ) - Rl (d x) i l)^2 ∂μ) ≤ 2*Real.exp (-(l:ℝ)) := by
  have he := h.error (p:=2) hd (by decide) (by push_cast; linarith) i l
  simp only [sq_abs] at he
  exact ⟨(memLp_two_iff_integrable_sq ((measurable_of_countable
    (fun y : Data k => (R y i:ℝ) - Rl y i l)).comp hd).aestronglyMeasurable).mpr he.1,he.2⟩

lemma WitnessMoment.incr (h : WitnessMoment μ d B) (hd : Measurable d)
    (hB : 300000 ≤ B) (i : Site k) (l : ℕ) :
    MemLp (fun x => increment (d x) i l) 2 μ ∧
      (∫ x,(increment (d x) i l)^2 ∂μ) ≤ 8*Real.exp (-(l:ℝ)) := by
  let G (j : ℕ) (x : Ω) := (R (d x) i:ℝ) - Rl (d x) i j
  have hm (j) : MemLp (G j) 2 μ := (h.error₂ hd hB i j).1
  have hh (j) := (h.error₂ hd hB i j).2
  have he : (fun x => increment (d x) i l) = G l - G (l+1) := by
    ext x; simp only [Pi.sub_apply,G,increment];ring
  have hi : MemLp (fun x => increment (d x) i l) 2 μ := he.symm ▸ ((hm l).sub (hm (l+1)))
  refine ⟨hi,?_⟩
  have hu (x) : (increment (d x) i l)^2 ≤ 2*(G l x)^2 + 2*(G (l+1) x)^2 := by
    rw [congrFun he x,Pi.sub_apply]
    nlinarith [sq_nonneg (G l x+G (l+1) x)]
  have hj (j) : Integrable (fun x => 2*(G j x)^2) μ := (hm j).integrable_sq.const_mul 2
  refine (integral_mono hi.integrable_sq ((hj l).add (hj (l+1))) hu).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hj _) (hj _),integral_const_mul,integral_const_mul]
  have hx : Real.exp (-((l+1:ℕ):ℝ)) ≤ Real.exp (-(l:ℝ)) := by
    rw [Real.exp_le_exp];push_cast;linarith
  unfold G
  linarith only [hh l,hh (l+1),hx]

end Debye.Lift
