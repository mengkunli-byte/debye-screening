import DBWeakPole

/-! Exact self-energy renormalisation of a moving charge. -/
open MeasureTheory Finset Filter Topology Real
noncomputable section
namespace Debye.GreenCut
open Grid Radial
variable {q : Square} {x : Plane} {R d : ℝ} {p : ∀ N, Row q N}
variable (C : GreenCut x R)

lemma E_eq : 2*π * C.E =
    -(2*π) * ∫ y, C.g.1 y * (C.χ.times C.L).1 y := by
  rw [←C.g_pair,pair,pair,E,mul_inv_cancel_left₀ (by positivity : 2*π ≠ 0),
    ← integral_sub (dot_int _ _) (dot_int _ _)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [dot_coords,d_times]
  change _ = _ - ((C.L.dir _).1 y *
    (C.χ.1 y * _ + C.χ.1 y*C.L.1 y * _) + (C.L.dir _).1 y *
    (C.χ.1 y * _ + C.χ.1 y*C.L.1 y * _))
  ring

lemma edge_L (hx : x ∈ q.core R) :
    Tendsto (fun N => edgeCost (C.χd q N) (C.Ld q N)) atTop (𝓝 (2*π*C.E)) := by
  let B := C.χ.times C.L
  have hs := (scalar_sum q (C.g.diff.continuous.mul B.diff.continuous)).const_mul (2*π)
  simp only [Pi.mul_apply] at hs
  rw [int_in (C.g_support.trans (support_ball hx)) B.1] at hs
  let v (N : ℕ) := C.χd q N * C.Ld q N
  have h : Tendsto (fun N => 2*π * ∑ i, testArray q N C.g i * v N i) atTop
      (𝓝 (2*π * ∫ y, C.g.1 y * B.1 y)) := by
    simpa only [mul_sum,mul_assoc,testArray,v,Pi.mul_apply,B,Test.times,χd,Ld,sampleAt,pick] using hs
  rw [C.E_eq,neg_mul]
  suffices Tendsto (fun N => -(edgeCost (C.χd q N) (C.Ld q N))) atTop
      (𝓝 (2*π * ∫ y, C.g.1 y * B.1 y)) by
    simpa only [neg_neg] using this.neg
  have ht := scalar_sum q B.diff.continuous.abs
  let A := 1 + |(∫ y in q.inside, |B.1 y|)|
  have ha : 0 < A := by unfold A; positivity
  have hu : ∀ᶠ N in atTop, mesh N ^2 * ∑ i, |v N i| ≤ A := by
    have hg : (∫ y in q.inside, |B.1 y|) < A := by unfold A; linarith [le_abs_self (∫ y in q.inside, |B.1 y|)]
    exact ht.eventually (ge_mem_nhds hg)
  have hz : Tendsto (fun N => bracket (C.χd q N) (C.Ld q N) (v N) -
        2*π * ∑ i, testArray q N C.g i * v N i) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have hδ := div_pos (half_pos he) ha
    filter_upwards [hu,C.smooth_bracket hx hδ] with N hN hn
    rw [Real.dist_eq,sub_zero]
    exact (hn (v N)).trans_lt ((mul_le_mul_of_nonneg_left hN hδ.le).trans_lt
      (by rw [div_mul_cancel₀ _ ha.ne']; exact half_lt_self he))
  simpa only [v,bracket_self,sub_add_cancel,zero_add] using hz.add h

lemma edge_U (hx : x ∈ q.core R) (hp : tracks q x p) :
    Tendsto (fun N => edgeCost (C.χd q N) (kernelAt (mesh N) (p N))) atTop
      (𝓝 (2*π*C.E)) := by
  obtain ⟨M,hM,hb⟩ := bounded_sample C.L
  obtain ⟨A,hA,hg⟩ := bounded_grad q C.χ
  have hz : Tendsto (fun N => edgeCost (C.χd q N) (kernelAt (mesh N) (p N)) -
      edgeCost (C.χd q N) (C.Ld q N)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    let t := min 1 (ε/2/((2*M+1)*A))
    have ht : 0 < t := by unfold t; positivity
    filter_upwards [C.touch_small hp ht, hg] with N hn hN
    rw [Real.dist_eq,sub_zero]
    have hb' : ∀ i, |C.Ld q N i| ≤ M := fun i => hb _
    refine (edge_compare ht.le hM.le hn hb').trans_lt ?_
    have ht' : t*(2*M+t) ≤ (ε/2/((2*M+1)*A))*(2*M+1) :=
      mul_le_mul (min_le_right _ _) (by unfold t; exact add_le_add_right (min_le_left _ _) _) (by positivity) (by positivity)
    apply lt_of_le_of_lt (mul_le_mul ht' hN (grad_nonneg _) (by positivity))
    rw [mul_assoc,div_mul_cancel₀ _ (by positivity : (2*M+1)*A ≠ 0)]
    exact half_lt_self he
  simpa only [sub_add_cancel,zero_add] using hz.add (C.edge_L hx)

lemma Td_energy (hx : x ∈ q.core R) (hp : tracks q x p) :
    Tendsto (fun N => form (C.Td q N (p N)) (C.Td q N (p N)) -
      2*π*(Pot.drift-log (mesh N))) atTop (𝓝 (2*π*C.E)) := by
  apply (C.edge_U hx hp).congr'
  filter_upwards [C.χd_wall hx,C.χd_top hp] with N hw ht
  have h := bracket_self (C.χd q N) (kernelAt (mesh N) (p N))
  rw [bracket,kernelAt_weak _ _ _ _ hw ht,Pi.mul_apply,ht,one_mul,kernelAt_diag] at h
  unfold Td
  linarith only [h]

end Debye.GreenCut
