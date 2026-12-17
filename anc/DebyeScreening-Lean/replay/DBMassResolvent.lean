import DBMassAxes

/-! An ultraviolet-uniform bound for the square of the reflecting resolvent.
The mixed term is paid by the full Laplacian, not the Dirichlet energy. -/
open Finset MeasureTheory
noncomputable section
namespace Debye.Mass
open Grid RealBox
variable {n : ℕ} {r d h : ℝ}

lemma grad_pos (x : Heights n) : 0 ≤ ∑ j,lap x j*x j := by
  simp only [lap,Pi.add_apply,add_mul,sum_add_distrib,ax_sq,ay_sq,oneCost]
  positivity

lemma sob (hr : 0 ≤ r) (hn : r ≤ n) (x : Heights n) (i : Site n) :
    r^2 * x i ^ 2 ≤ 9 * ∑ j,(x j+r^2*lap x j)^2 := by
  rcases i with ⟨i,j⟩
  have h := mul_le_mul_of_nonneg_left (line_sob hr hn (fun k => x (k,j)) i) hr
  have h₁ := sum_le_sum (s:=univ) fun k _ => line_sob hr hn (fun l => x (k,l)) j
  have h₂ := sum_le_sum (s:=steps n) fun e _ => line_sob hr hn (dX x e) j
  simp only [sum_add_distrib,←mul_sum] at h₁ h₂
  have e₁ : r * (∑ k,x (k,j)^2) ≤ 3*(∑ p, x p^2) + r^2*(∑ p,ay x p*x p) := by
    rw [ay_sq,Fintype.sum_prod_type]
    exact h₁
  have e₂ : r * oneCost (fun k => x (k,j)) ≤ 3*(∑ p,ax x p*x p) + r^2*mixed x := by
    rw [ax_sq]
    conv_rhs => lhs;rhs;unfold oneCost;rw [sum_comm]
    exact h₂
  have e₃ : (∑ p,(x p+r^2*lap x p)^2) =
      (∑ p,x p^2) + 2*r^2*(∑ p,lap x p*x p) + (r^2)^2*(∑ p,(lap x p)^2) := by
    rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [e₃]
  have e₄ : (∑ p,lap x p*x p) = (∑ p,ax x p*x p) + ∑ p,ay x p*x p := by
    simp [lap,add_mul,sum_add_distrib]
  have e₅ := mul_le_mul_of_nonneg_left (mixed_bound x) (sq_nonneg (r^2))
  have e₆ := mul_nonneg (sq_nonneg (r^2)) (sum_nonneg (s:=univ) (fun i _ => sq_nonneg (lap x i)))
  have e₇ := mul_nonneg (sq_nonneg r) (grad_pos x)
  linarith only [h,e₁,mul_le_mul_of_nonneg_left e₂ (sq_nonneg r),
    congrArg (fun a => r^2*a) e₄,e₅,e₆,e₇]

def auxBox (n : ℕ) (d h : ℝ) := box n d 0 h .N

lemma aux_ground (hd : 0 < d) (hh : 0 < h) : (auxBox n d h).Grounded :=
  grounded _ _ _ _ _ hd hh.le (Or.inr hh)

lemma polar_delta (x : Heights n) (i : Site n) :
    (auxBox n d h).polar x (Pi.single i 1) = h*x i+stiffness d * lap x i := by
  simp [auxBox,polar_lap,Pi.single_apply]

lemma equation (v : Heights n) (hd : 0 < d) (hh : 0 < h)
    (i : Site n) :
    let x := (auxBox n d h).solve (source v)
    h*x i+stiffness d * lap x i = v i := by
  dsimp only
  rw [←polar_delta,polar_solve _ (aux_ground hd hh),source_apply]
  simp [Pi.single_apply]

lemma aux_row (hd : 0 < d) (hh : 0 < h) (i : Site n) :
    h*(∑ j,(auxBox n d h).green i j) = 1 := by
  have he := (auxBox n d h).polar_solve (aux_ground hd hh) (LinearMap.proj i) (fun _ => 1)
  simpa [RealBox.polar,green,auxBox,box,←mul_sum] using he

lemma aux_nn (hd : 0 < d) (hh : 0 < h) (i j : Site n) :
    0 ≤ (auxBox n d h).green i j := by
  let B := auxBox n d h
  let x := B.solve (LinearMap.proj i)
  let y := fun l => min (x l) 0
  have hb : B.Grounded := aux_ground hd hh
  have he : B.polar y y ≤ B.polar x y := by
    apply add_le_add
    · apply sum_le_sum
      intro l _
      by_cases hx : x l ≤ 0
      · simp [y,min_eq_left hx]
      simp [y,min_eq_right (le_of_not_ge hx)]
    apply sum_le_sum
    intro e _
    rw [mul_assoc,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ stiffness d by unfold stiffness;positivity)
    dsimp [y]
    rcases le_total (x e.1) 0 with ha|ha <;> rcases le_total (x e.2) 0 with hb'|hb' <;>
      simp only [min_eq_left, min_eq_right, *] <;> nlinarith
  rw [polar_diag,show B.polar x y = y i from B.polar_solve hb (LinearMap.proj i) y] at he
  have hy : y = 0 := by
    by_contra hn
    exact (B.q_pos hb hn).not_ge (he.trans (min_le_right _ _))
  change 0 ≤ x j
  exact le_trans (show 0 ≤ y j by simp [hy]) (min_le_left _ _)

theorem aux_square (hd : 0 < d) (hh : 0 < h) (hr : 0 < r) (hn : r ≤ n)
    (hrel : h*r^2 = stiffness d) (i : Site n) :
    h^2*r^2 * (∑ j,((auxBox n d h).green i j)^2) ≤ 9 := by
  let B := auxBox n d h
  let v := B.green i
  let x := B.solve (source v)
  have he : x i = ∑ j,v j ^2 := by
    rw [show x = B.solve (source v) from rfl,solve_source B (aux_ground hd hh)]
    apply sum_congr rfl
    intro j _
    rw [green_symm B (aux_ground hd hh) j i,sq]
  have hf (j : Site n) : h * (x j + r^2 * lap x j) = v j := by
    rw [mul_add,←mul_assoc h,hrel]
    exact equation v hd hh j
  let t := ∑ j,v j ^2
  have hs : (h^2*r^2*t)*t ≤ 9*t := by
    have hc := mul_le_mul_of_nonneg_left (sob hr.le hn x i) (sq_nonneg h)
    rw [mul_left_comm (h^2) 9, mul_sum] at hc
    simp only [←mul_pow,hf,he] at hc
    dsimp [t]
    linarith only [hc]
  rcases lt_or_eq_of_le (show 0 ≤ t from sum_nonneg fun _ _ => sq_nonneg _) with ht|ht
  · exact le_of_mul_le_mul_right hs ht
  change h^2*r^2*t ≤ 9
  rw [←ht,mul_zero];norm_num

end Debye.Mass
