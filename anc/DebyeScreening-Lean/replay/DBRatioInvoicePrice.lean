import DBRatioRamp
/-! The real-field price of a finite pin insertion from one square
susceptibility estimate and patch geometry. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Slits
open Grid Grid.Poisson Pins
variable {n m N R : ℕ} {d A t : ℝ} {b : Wall} {H X : Finset (Site n)}
   {c i j : Site n} {P : SquareBlock n m} {B : RealBox (Site n)}

variable {V : ℝ}

def spanPrice (d : ℝ) := 162 * (81 / (4*stiffness d)) + 81/2
def allowance (d V : ℝ) := 524288 * (|V| + spanPrice d)
def energyPrice (d V : ℝ) := 162 * stiffness d * (allowance d V + allowance d V)

namespace RingBox
variable (u : RingBox P c R N)
include u

lemma strip (hk : 0 < stiffness d) :
    stripPrice d (4*N) P.points.card ≤ spanPrice d * (N:ℝ)^4 := by
  have hm : (m:ℝ) ≤ 9*N := by exact_mod_cast u.diameter
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast u.pos
  have hu : (P.points.card:ℝ) ≤ 81*N^2 := by
    rw [P.count,Nat.cast_pow]
    nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2]
  have hv : (2*(4*(N:ℝ))+1)^2 ≤ 81*N^2 := by
    have : 2*(4*(N:ℝ))+1 ≤ 9*N := by linarith
    nlinarith only [pow_le_pow_left₀ (by positivity) this 2]
  rw [stripPrice]
  apply (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
    (div_le_div_of_nonneg_right hv (by positivity : 0 ≤ 4*stiffness d)) (by positivity)
    (by positivity)) (div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 2))).trans
  unfold spanPrice
  rw [add_mul]
  apply add_le_add
  · exact le_of_eq (by ring)
  linarith only [pow_le_pow_right₀ hn (by norm_num : 2 ≤ 4)]

lemma sample (hf : Focus B (box n d A t b) P.points) (h : Admits B Hᶜ)
    (ht : 0 ≤ t) (ha : 0 ≤ A)
    (hv : (∫ x,(∑ i∈P.points,x i)^2 ∂(ground B H).law) ≤ V*(N:ℝ)^4)
    (hi : rangeOf c i ≤ 2*N) :
    (∫ x,(extension (ground B H) P.points x i)^2 ∂(ground B H).law) ≤ allowance d V := by
  have hn := u.pos
  apply (ext_point' hf h ht ha i hn u.inner u.widthBound (u.enclosed hi) hv).trans
  rw [div_le_iff₀ (by positivity),allowance]
  linarith only [u.strip (d:=d) (h.1.trans_eq hf.coeff),
    mul_le_mul_of_nonneg_right (le_abs_self V) (by positivity : 0 ≤ (N:ℝ)^4)]

lemma mean (hf : Focus B (box n d A t b) P.points) (h : Admits B Hᶜ)
    (ht : 0 ≤ t) (ha : 0 ≤ A)
    (hv : (∫ x,(∑ i∈P.points,x i)^2 ∂(ground B H).law) ≤ V*(N:ℝ)^4)
    (hx : ∀ i∈X,rangeOf c i ≤ N) :
    AvgEnergy (ground B H) P.points X (energyPrice d V) := by
  have hb : (ground B H).bonds ⊆ bonds n := (filter_subset _ _).trans hf.sub
  have hg := ground_grounded _ _ h
  apply jump_mean hg (ramp c N) u.zero (fun i hi => ramp_one u.pos (hx i hi))
    (V:=allowance d V)
  · intro e he hn
    obtain ⟨hi,hj⟩ := active u.pos ((mem_bonds _).mp (hb he)) hn
    exact ⟨u.sample hf h ht ha hv hi,u.sample hf h ht ha hv hj⟩
  · have hk : 0 < stiffness d := h.1.trans_eq hf.coeff
    have hs : 0 ≤ allowance d V := by unfold allowance spanPrice; positivity
    have he := u.edge hg.1 hb
    rw [show (ground B H).K = stiffness d from hf.coeff] at he
    exact mul_le_mul_of_nonneg_right he (add_nonneg hs hs)

end RingBox

end Debye.Slits
