import DBRatioIncrement
open Finset
noncomputable section
namespace Debye.Grid
open Poisson

lemma SquareBlock.point_dist {n k : ℕ} (P : SquareBlock n k) (i v : Site k) :
    Poisson.dist (node (P.put i)) (node (P.put v)) = Poisson.dist (node i) (node v) := by
  simp only [P.node_put,Poisson.dist,Prod.fst_add,Prod.snd_add,Int.cast_add,
    add_sub_add_right_eq_sub]

variable {Q q : Square} {j k : ℕ} {s : Fin j}
    {P : SquareBlock (order Q j) k} {d : ℝ}

def absorb (Q q : Square) {j k : ℕ} (P : SquareBlock (order Q j) k)
    (d : ℝ) (p : Site (order Q j)) (t : ℝ) : Heights k :=
  (-t) • P.projection (cutoff Q q j * P.response d p)

namespace Panel
variable (h : Panel Q q s P)
include h

lemma absorb_energy (hd : 0 < d) {p : Site (order Q j)} (hp : p ∉ P.points) (t : ℝ) :
    (box k d 0 0 .D).q (absorb Q q P d p t) ≤
      (Real.sqrt (localEnergy d q.radius) * (mesh j * |t|))^2 := by
  have he : P.inject (P.projection (cutoff Q q j * P.response d p)) =
      cutoff Q q j * P.response d p := P.restore _ (by intro i hi; simp [h.zero hi])
  rw [absorb,RealBox.q_smul,neg_sq,←P.q_inject d 0 0,he,mul_pow,
    Real.sq_sqrt (energy_nonnegative hd _),mul_pow,sq_abs]
  exact (mul_le_mul_of_nonneg_left (h.caccioppoli hd hp 0) (sq_nonneg t)).trans_eq (by ring)

lemma absorb_local (hd : 0 < d) {f : Heights (order Q j) → ℝ} (hf : Local Q q j f)
    (x : Heights (order Q j)) (p : Site (order Q j)) (t : ℝ) (u : Heights k) :
    f (P.fill d (x + t • Pi.single p 1) (u + absorb Q q P d p t)) =
      f (P.fill d x u) := by
  have he : P.inject (P.projection (cutoff Q q j * P.response d p)) =
      cutoff Q q j * P.response d p := P.restore _ (by intro i hi; simp [h.zero hi])
  apply hf
  intro i hi
  rw [SquareBlock.fill,SquareBlock.fill,P.lift_add hd,absorb,map_add,map_smul,he]
  simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,h.one hi,one_mul,
    SquareBlock.response,smul_eq_mul]
  ring

lemma nearest (p : Site (order Q j)) :
    ∃ v : Site k, ∀ i : Site k,
      1 + Poisson.dist (node i) (node v) ≤ 2 * (1+Poisson.dist (node (P.put i)) (node p)) := by
  have hn : 0 < k := s.pos.trans_le h.lower
  have hh : (univ : Finset (Site k)).Nonempty := ⟨(⟨0,hn⟩,⟨0,hn⟩),mem_univ _⟩
  obtain ⟨v,_,hv⟩ := exists_min_image univ
    (fun i => Poisson.dist (node (P.put i)) (node p)) hh
  refine ⟨v,fun i => ?_⟩
  have hx := Poisson.tri (node (P.put i)) (node p) (node (P.put v))
  rw [P.point_dist,dist_sym (node p)] at hx
  linarith only [hx,hv i (mem_univ _)]

theorem absorb_phase (hd : 0 < d) {p : Site (order Q j)} (hp : p ∉ P.points)
    (x : Heights (order Q j)) (t : ℝ) :
    ∃ v : Site k, ∀ i : Site k,
      |P.projection (P.lift d (x+t • Pi.single p 1)) i +
        absorb Q q P d p t i - P.projection (P.lift d x) i| *
      (1+Poisson.dist (node i) (node v)) ≤ 16 * |t| := by
  obtain ⟨v,hv⟩ := h.nearest p
  refine ⟨v,fun i => ?_⟩
  have he : P.projection (P.lift d (x+t • Pi.single p 1)) i + absorb Q q P d p t i -
      P.projection (P.lift d x) i = t*((1-cutoff Q q j (P.put i))*P.response d p (P.put i)) := by
    simp only [SquareBlock.projection,P.lift_add hd,absorb,Pi.add_apply,Pi.smul_apply,
      Pi.mul_apply,SquareBlock.response,smul_eq_mul]
    ring
  have hu : |1 - cutoff Q q j (P.put i)| ≤ 1 := by
    unfold cutoff clip
    exact abs_le.mpr ⟨by linarith only [min_le_left (1:ℝ) (max 0
      (4 * (q.radius+3/2-level Q q j (P.put i))))],sub_le_self _ (le_min zero_le_one
      (le_max_left _ _))⟩
  have hx := P.response_estimate hd hp (P.put i) (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  rw [he,abs_mul,abs_mul]
  have h0 := dist_nn (node i) (node v)
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu
    (abs_nonneg _)) (abs_nonneg _)) (hv i) (by positivity) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_left hx (abs_nonneg t)]

end Panel
end Debye.Grid
