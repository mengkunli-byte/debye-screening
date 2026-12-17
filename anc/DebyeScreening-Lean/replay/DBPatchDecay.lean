import DBPatchGeometry

/-!
# Exponential connection decay at fixed bulk windows

Only the analytic inputs are left: unmarked, local periodic comparison,
and the finite susceptibility estimate. The ordering of limits is
encoded in MeshControl and GridChi. There is no simultaneous-limit or
wall-uniform hypothesis in this argument.
-/
noncomputable section
open Filter
namespace Debye.Cross
open Grid

variable {s N : ℕ} {β z bK C T p D : ℝ} {Q : Square}

theorem MeshControl.decay (hm : MeshControl β z bK s T p) (hd : 0 < β)
    (hχ : GridChi β z bK C) (hs : 0 < s) (hC : C/(s:ℝ)^2 ≤ 1/4)
    (hT : 1 ≤ 2*T) (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : Rate p) :
    ConnectionDecay β z bK (exponent s) := by
  intro R hR
  let H := ⌈2*(R+4)⌉₊
  let A := ((2*H+1:ℕ):ℝ)
  have hA : 0 < A := by unfold A; positivity
  have hH : 2*(R+4) ≤ (H:ℝ) := Nat.le_ceil _
  let Z := Real.exp (scaleD s (cutoff s R))
  have hZ : 0 < Z := Real.exp_pos _
  let K := A + Z + 1
  have hK : 0 < K := by unfold K; positivity
  have ha : A^2 ≤ K^2 := by unfold K; nlinarith
  refine ⟨K,hK,?_⟩
  intro q r D hq hr' hsep _ δ hδ
  rcases le_total D (cutoff s R) with hc|hc
  · have hz : Real.exp (scaleD s D) ≤ Z := Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right hc (by positivity))
    have hx : 1 ≤ K^2 * Real.exp (-2*exponent s*D) := by
      rw [exponent_mul,Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
      exact hz.trans (by unfold K; nlinarith)
    filter_upwards with Q
    filter_upwards with N a b _ _
    exact (rough _ (grounded _ _ _ _ _ hd le_rfl (Or.inl rfl)) a b).trans
      (hx.trans (le_add_of_nonneg_right hδ.le))
  let U := C/(s:ℝ)^2
  let w := scaleD s D
  let M := fun Q => Real.exp (-w)+Real.exp (-(depth s Q:ℝ)/8)+16*U/mass (depth s Q)
  have hu : ∀ᶠ Q in Square.exhaust, M Q ≤ Real.exp (-w) + δ/A^2 :=
    exhaust (D:=w) (V:=U) (A:=M) (deep hs) (Eventually.of_forall fun _ => le_rfl)
      _ (by positivity)
  filter_upwards [fit_eventual hs,of_grid_chi hχ,hm,hu,
    Square.large (‖q.center‖ + (R+4) + (D/4+s+1) + 45*s)] with Q hf hqχ hqc he hl
  filter_upwards [hqχ,hqc,eventually_ge_atTop 1] with N hn hN hpos a b haa hbb
  have hpos' : 0 < N := hpos
  have hG := hf.surround hpos' hq hr' hsep hc hl hH haa hbb
  have heq : C*(N:ℝ)^2/(((s*N)^2:ℕ):ℝ) = U := by
    unfold U
    push_cast
    field_simp
  have hb := patch_bound (stage β z bK Q N) (grounded _ _ _ _ _ hd le_rfl (Or.inl rfl))
    (Finset.Subset.refl _) hn (hf.tile hpos') (heq.le.trans hC) hT hf.pos hp hp' hr hN hG
  rw [heq] at hb
  refine hb.trans ?_
  rw [exponent_mul]
  calc
    A^2*M Q ≤ A^2*(Real.exp (-w)+δ/A^2) := by gcongr
    _ = A^2*Real.exp (-w)+δ := by rw [mul_add,mul_div_cancel₀ _ (by positivity)]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le) _

end Debye.Cross
