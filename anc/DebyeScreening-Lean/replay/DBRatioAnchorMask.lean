import DBRatioMean

/-! Keep only the tilt on the complement of a smaller square. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid.SquareBlock
open Poisson
variable {n k : ℕ} (P : SquareBlock n k) {d q bK z S a t : ℝ}

def outer (A : ℝ) (θ x : Heights n) : ℝ :=
  A * ∑ i, if i ∈ P.points then 0 else Real.cos (θ i + x i)

lemma outer_formula (A : ℝ) (θ : Heights n) (d : ℝ) (x : Heights n) (u : Heights k) :
    weightPhase A θ (P.fill d x u) =
      P.outer A θ x + weightPhase A (P.projection (θ+P.lift d x)) u := by
  let g (i : Site n) := Real.cos (θ i+P.fill d x u i) -
    (if i ∈ P.points then 0 else Real.cos (θ i+x i))
  have hg : ∀ i,i ∉ P.points → g i = 0 := by
    intro i hi
    simp [g, hi, P.outside d x u i hi]
  rw [weightPhase,outer,weightPhase,← mul_add]
  apply congrArg (A * ·)
  rw [← sub_eq_iff_eq_add',← sum_sub_distrib]
  change (∑ i,g i) = _
  rw [← P.restrict_sum g hg]
  apply sum_congr rfl
  intro i _
  have hi : P.put i ∈ P.points := mem_map.mpr ⟨i,mem_univ _,rfl⟩
  simp [g,hi,P.projected,projection,add_assoc]

lemma outer_exp (h : LocalBox n a S d q) (θ : Heights n) :
    SqBound (normalLaw n d) (fun x => Real.exp (P.outer (act d z bK a) θ x))
      (densityCost d q bK z S) := by
  have := Grid_normal h.pos n
  let A := act d z bK a
  let η (i : Site n) := if i ∈ P.points then θ i + Real.pi else θ i
  have hx (x : Heights n) : Real.exp (P.outer A θ x)^2 =
      Real.exp (weightPhase A θ x) * Real.exp (weightPhase A η x) := by
    rw [sq, ←Real.exp_add, ←Real.exp_add,outer,weightPhase,weightPhase,←mul_add,←mul_add,
      ←sum_add_distrib,←sum_add_distrib]
    congr 2
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ P.points
    · simp [η,hi,add_right_comm (θ i) Real.pi,Real.cos_add_pi]
    simp [η,hi]
  have hc := zero_le_one.trans (densityCost_one d q bK z S)
  have step (φ : Heights n) : SqBound (normalLaw n d)
      (fun x => Real.exp (weightPhase A φ x)) (densityCost d q bK z S) := by
    have hs := h.phase_sq (z:=z) (bK:=bK) φ
    exact ⟨hc,(memLp_two_iff_integrable_sq
      (weightPhase_cont φ).rexp.measurable.aestronglyMeasurable).mpr
      (hs.mem.integrable (by norm_num)), (le_abs_self _).trans hs.first⟩
  have hm : Continuous (P.outer A θ) := by
    unfold outer
    apply continuous_const.mul
    apply continuous_finsetSum
    intro i _
    by_cases hi : i ∈ P.points <;> simp only [hi, ↓reduceIte] <;> fun_prop
  refine ⟨hc,(memLp_two_iff_integrable_sq hm.rexp.measurable.aestronglyMeasurable).mpr ?_,?_⟩
  · simp_rw [hx]
    exact (step θ).mem.integrable_mul (step η).mem
  · change (∫ x, Real.exp (P.outer A θ x)^2 ∂normalLaw n d) ≤ _
    simp_rw [hx]
    rw [sq]
    exact (le_abs_self _).trans ((step θ).cs (step η))

lemma outer_delta (h : LocalBox n a S d q) (hu : 1+d ≤ q+q) (v : Site n)
    {θ φ : Heights n}
    (hδ : ∀ i,|φ i-θ i| *(1+Poisson.dist (node i) (node v)) ≤ 16 * |t|) :
    SqBound (normalLaw n d)
      (fun x => P.outer (act d z bK a) φ x - P.outer (act d z bK a) θ x)
      (2 * (changeK d q z bK S * (a*|t|))) := by
  let ψ (i : Site n) := if i ∈ P.points then θ i else φ i
  have e : (fun x => P.outer (act d z bK a) φ x - P.outer (act d z bK a) θ x) =
      fun x => weightPhase (act d z bK a) ψ x - weightPhase (act d z bK a) θ x := by
    funext x
    rw [outer,outer,weightPhase,weightPhase,←mul_sub,←mul_sub,
      ← sum_sub_distrib,← sum_sub_distrib]
    apply congrArg (act d z bK a * ·)
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ P.points <;> simp [ψ,hi]
  rw [e]
  refine SqBound.mono ?_ (show changeK d q z bK S * (a*|t|) ≤ _ by
    have h₁ := h.step
    have h₂ := change_nonneg (d:=d) (z:=z) (bK:=bK) h.upper ((zero_le_one.trans h.inner).trans h.outer)
    exact le_mul_of_one_le_left (by positivity) (by norm_num))
  apply change_estimate h.pos h.margin hu h.upper h.sites h.step h.inner h.outer θ ψ t v
  intro i
  by_cases hi : i ∈ P.points
  · simp [ψ,hi]
  simpa only [ψ,hi,↓reduceIte] using hδ i

end Debye.Grid.SquareBlock
