import DBTubeSub
/-! A uniform normalized budget from the rectangular stencil. -/
open MeasureTheory Finset Real
open scoped Classical
noncomputable section
namespace Debye.Tube
open Grid RealBox Cross Cross.Cordon

def scale (d : ℝ) := Real.sqrt (low (stiffness d)/3)
def loss (d : ℝ) := 96 * Real.exp (high (stiffness d)/2) / (scale d)^4

lemma scale_pos {d : ℝ} (hd : 0<d) : 0 < scale d :=
  Real.sqrt_pos_of_pos (div_pos (low_pos (by unfold stiffness;positivity)) (by norm_num))

lemma loss_pos {d : ℝ} (hd : 0<d) : 0 < loss d := by
  have := scale_pos hd
  unfold loss
  positivity

variable {m N : ℕ} {d τ q z bK : ℝ} {b : Bool} {a : Dir} {x : Cell}
    {B : RealBox (Site m)}

theorem budget (Z : Zone m b N x a) (e : Tiles N ≃ Subtype Z.I)
    (h : B.Grounded) (hm : Model B Z.I d τ e)
    (hcharge : ∀u,Z.charge u=rod e 0 u * rod e 12 u)
    (hA : ∀ i,B.activity i = act d z bK (mesh N))
    (hd : 0 < d) (hdq : d < q) (hq : q < 1)
    (ht : 0 < τ) (hs : τ ≤ (mesh N)^2) (hn : 8≤N) :
    Z.Budget B (area N (scale d)) (loss d) ((pay d bK q z)^2) := by
  have H := fourth_cross B Z.I h _ _ (by positivity : 0 < (N:ℝ)^2)
    (hm.high h hd ht 0) (hm.high h hd ht 12)
  refine ⟨?_,?_,?_,?_,reciprocal e h hA (hm.fits hs) hd hdq hq (by omega)⟩
  · rw [funext hcharge]
    exact mul_int _ _ h _ _
  · simp_rw [hcharge]
    exact H.1
  · simp_rw [hcharge]
    rw [second_cross _ _ h]
    apply le_trans _ (hm.low h hd ht hs hn)
    have hk : 0 < stiffness d := by unfold stiffness;positivity
    rw [area,mul_pow,scale,sq_sqrt (by have := low_pos hk;positivity)]
    exact le_of_eq (by ring)
  · simp_rw [hcharge]
    apply H.2.trans_eq
    have := scale_pos hd
    rw [area,mul_pow,loss,←mul_assoc,div_mul_cancel₀ _ (by positivity)]
end Debye.Tube
