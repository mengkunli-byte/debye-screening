import DBFlowEdge
/-! # Uniform point resistance with the exact coefficient -/
open Real Finset
noncomputable section
namespace Debye
namespace Flow
open Grid
variable {n : ℕ} {d : ℝ}

lemma completion (hd : 0 < d) (X Y a b : ℝ) :
    (X*a+Y*b)/π - stiffness d * (a^2+b^2) ≤
      d/π * (X^2+Y^2) := by
  unfold stiffness
  have hp := Real.pi_pos
  field_simp
  nlinarith [sq_nonneg (2*d*X-a),sq_nonneg (2*d*Y-b)]

lemma dual_point (hd : 0 < d) (x : Site n) (u : Heights n) :
    2*u x - (box n d 0 0 .D).q u ≤ 2*d*Real.log n + 20000*d := by
  have ht := sum_le_sum (s:=univ) fun z _ =>
    completion hd (horiz (shift x) z) (vert (shift x) z) (dX u z) (dY u z)
  rw [sum_sub_distrib,← sum_div,divergence,← mul_sum,← mul_sum,← energy d 0 u] at ht
  rw [show 2*π*u x/π = 2*u x by field_simp] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_left (total_price (Fin.pos x.1) (shift x))
    (by positivity : 0 ≤ d/π)).trans ?_)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith only [mul_lt_mul_of_pos_right Real.pi_gt_three hd,hd]

end Flow
namespace Grid

theorem green_diag_le {d : ℝ} (hd : 0 < d) {n : ℕ} (x : Site n) :
    (box n d 0 0 .D).green x x ≤ 2*d*Real.log n + 20000*d := by
  have hg := grounded n d 0 0 .D hd le_rfl (Or.inl rfl)
  exact ((box n d 0 0 .D).dualVar_isLUB hg (LinearMap.proj x)).2
    (by rintro _ ⟨u,rfl⟩; exact Flow.dual_point hd x u)

end Grid
end Debye
