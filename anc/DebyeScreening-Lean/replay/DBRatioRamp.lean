import DBRatioDistance
/-! A cutoff costing a constant total edge energy, at distance at least N
from the exterior response, even with punctures. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Slits
open Grid Grid.Poisson Pins
variable {n m N R : ℕ} {d A t : ℝ} {b : Wall} {H X : Finset (Site n)}
   {c i j : Site n} {P : SquareBlock n m} {B : RealBox (Site n)}


def ramp (c : Site n) (N : ℕ) (i : Site n) := clip (2 - (rangeOf c i:ℝ) / N)

lemma ramp_one (hN : 0 < N) (hi : rangeOf c i ≤ N) : ramp c N i=1 := by
  have hu : (rangeOf c i:ℝ) / N ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hi
  rw [ramp,clip,min_eq_left (le_max_of_le_right (by linarith only [hu]))]

lemma ramp_zero (hN : 0 < N) (hi : 2*N ≤ rangeOf c i) : ramp c N i=0 := by
  have hu : 2 ≤ (rangeOf c i:ℝ) / N := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hi
  rw [ramp,clip,max_eq_left (by linarith only [hu]),min_eq_right zero_le_one]

lemma active (hN : 0 < N) (hs : step i j) (hd : ramp c N i ≠ ramp c N j) :
    rangeOf c i ≤ 2*N ∧ rangeOf c j ≤ 2*N := by
  have h := close_step c hs
  by_contra hh
  have hi : 2*N ≤ rangeOf c i := by omega
  have hj : 2*N ≤ rangeOf c j := by omega
  exact hd ((ramp_zero hN hi).trans (ramp_zero hN hj).symm)

lemma ramp_cap (c : Site n) (hN : 0 < N) (hs : step i j) :
    (ramp c N i-ramp c N j)^2 ≤ ((N:ℝ)⁻¹)^2 := by
  rw [←sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  apply clip_lip.trans
  rw [sub_sub_sub_cancel_left,←sub_div,abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)),inv_eq_one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ⟨h1,h2⟩ := close_step c hs
  have h3 : (rangeOf c i:ℝ) ≤ (rangeOf c j:ℝ)+1 := by exact_mod_cast h1
  have h4 : (rangeOf c j:ℝ) ≤ (rangeOf c i:ℝ)+1 := by exact_mod_cast h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

namespace RingBox
variable (u : RingBox P c R N)
include u

lemma zero (i : Site n) (hi : i∉P.points) : ramp c N i=0 :=
  ramp_zero u.pos ((show 2*N ≤ R from by have := u.small; omega).trans
    (not_le.mp (mt u.mem.mpr hi)).le)

lemma edge (hk : 0 < B.K) (hb : B.bonds ⊆ bonds n) :
    slopeEnergy B (ramp c N) ≤ 162*B.K := by
  have hs := u.small
  have hd : (∑ e∈bonds n,(ramp c N e.1-ramp c N e.2)^2) ≤ P.points.card * (2*((N:ℝ)⁻¹)^2) := by
    apply edge_cap (sq_nonneg _)
    intro i j h he
    have hn : ramp c N i ≠ ramp c N j := fun hw => he (by simp [hw])
    exact ⟨u.mem.mpr ((active u.pos h hn).1.trans (by omega)),ramp_cap c u.pos h⟩
  rw [slopeEnergy,mul_comm 162]
  apply mul_le_mul_of_nonneg_left _ hk.le
  apply (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => sq_nonneg _)).trans
  apply hd.trans
  rw [P.count,Nat.cast_pow]
  have hm : (m:ℝ) ≤ 9*N := by exact_mod_cast u.diameter
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2)
    (by positivity : 0 ≤ 2*((N:ℝ)⁻¹)^2)).trans_eq
  have := u.pos
  field_simp
  ring

lemma response (h : Admits (ground (box n d A t b) H) P.points) (ht : 0 ≤ t)
    {p : Site n} (hp : p∉P.points) (hi : rangeOf c i ≤ 2*N) :
    |extension (ground (box n d A t b) H) P.points (Pi.single p 1) i| ≤
      8 * (N:ℝ)⁻¹ := by
  have hn := u.pos
  have hv := u.mem.mpr (hi.trans (by have := u.small; omega))
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (u.far hp hi) (abs_nonneg _)).trans
    (ext_poisson P h ht Subset.rfl u.inner hp i hv)

end RingBox

def shock (d : ℝ) := 8 * Real.sqrt (162*stiffness d)

lemma shock_nn (d : ℝ) : 0 ≤ shock d := by unfold shock;positivity

lemma RingBox.shock_bound (u : RingBox P c R N)
    (h : Admits (ground (box n d A t b) H) P.points) (ht : 0 ≤ t)
    (hx : ∀ i∈X,rangeOf c i ≤ N) :
    spike (ground (box n d A t b) H) P.points X (rim P.points N) (shock d) := by
  let G := ground (box n d A t b) H
  have hb : G.bonds ⊆ bonds n := filter_subset _ _
  intro p
  by_cases hp : OnRim P.points p
  · apply jump_spot h (ramp c N) u.zero (fun i hi => ramp_one u.pos (hx i hi)) p
      (V:=8*(N:ℝ)⁻¹)
    · intro e he hn
      obtain ⟨h₁,h₂⟩ := active u.pos ((mem_bonds _).mp (hb he)) hn
      exact ⟨u.response h ht hp.1 h₁,u.response h ht hp.1 h₂⟩
    · apply (mul_le_mul_of_nonneg_right (u.edge h.1 hb) (sq_nonneg _)).trans_eq
      have hk : 0 ≤ stiffness d := h.1.le
      simp only [rim,hp,↓reduceIte,shock,mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 162) hk)]
      change 162*stiffness d * _ = _
      ring
  rw [jump_remote h hp]
  simp [rim,hp,RealBox.q]

end Debye.Slits
