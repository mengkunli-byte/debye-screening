import DBTubeAxial
/-! A quantitative subsolution for transport between the two end tiles. -/
open Finset Real
noncomputable section
namespace Debye.Tube
open Grid Grid.Poisson
variable {N : ℕ} {K τ : ℝ}

def cost (K : ℝ) := 2*K*big K
lemma cost_pos (hk : 0<K) : 0 < cost K :=
  mul_pos (by positivity) (big_pos _)

def sub (N : ℕ) (K : ℝ) (p : Point) :=
  (N:ℝ)^2 * along N K p.1 * across N p.2 / cost K

lemma sub_nn (hk : 0<K) (N : ℕ) (p : Point) : 0 ≤ sub N K p :=
  div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (le_max_left _ _))
    (across_nn _ _)) (cost_pos hk).le

lemma sub_zero (hk : 0<K) (hn : 0<N) {z : Point}
    (hw : z.1=0 ∨ z.1=13*N+1 ∨ z.2=0 ∨ z.2=N+1) : sub N K z = 0 := by
  unfold sub
  rcases hw with h|h|h|h
  · rw [along_zero hn hk (Or.inl h),mul_zero,zero_mul,zero_div]
  · rw [along_zero hn hk (Or.inr h),mul_zero,zero_mul,zero_div]
  · rw [across_edge (Or.inl h),mul_zero,zero_div]
  rw [across_edge (Or.inr h),mul_zero,zero_div]

lemma op_sub (K τ : ℝ) (N : ℕ) (p : Point) :
    op K τ (sub N K) p =
    (τ*(N:ℝ)^2*along N K p.1*across N p.2 +
      K * ((N:ℝ)^2*dd (along N K) p.1) * across N p.2 +
      K * along N K p.1 * ((N:ℝ)^2*dd (across N) p.2)) / cost K := by
  unfold op lap four dd sub
  ring

theorem sub_le (hk : 0<K) (hn : 0<N) (ht : τ ≤ (mesh N)^2) (i : Tiles N) :
    op K τ (sub N K) (pt i) ≤ if i.1=12 then 1 else 0 := by
  let x := (pt i).1
  let y := (pt i).2
  have hc : (if i.1=12 then (1:ℝ) else 0) = cut N x := by simp only [cut,x,pt_last]
  have hs := across_nn N y
  have hx : 0 ≤ along N K x := le_max_left _ _
  have hd := mul_le_mul_of_nonneg_left (across_diff y hn) (mul_nonneg hk.le hx)
  have he := mul_le_mul_of_nonneg_right (along_diff x hn hk) hs
  have ha : τ*(N:ℝ)^2 ≤ 1 := by
    unfold mesh at ht
    apply (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans_eq
    rw [inv_pow,inv_mul_cancel₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_right ha (mul_nonneg hx hs)
  have hb : across N y ≤ 1 :=
    across_le y (zero_le_one.trans (pt_bounds i).2.2.1)
      ((pt_bounds i).2.2.2.trans (by omega))
  have hu := mul_le_mul_of_nonneg_left hb (mul_nonneg (cost_pos hk).le (cut_nn N x))
  rw [op_sub,hc,div_le_iff₀ (cost_pos hk)]
  unfold cost at hu ⊢
  change τ*(N:ℝ)^2*along N K x*across N y +
      K * ((N:ℝ)^2*dd (along N K) x) * across N y +
      K * along N K x * ((N:ℝ)^2*dd (across N) y) ≤ _
  linarith only [hd,he,hh,hu]

def part (N : ℕ) : Site (N/4) ↪ Site N where
  toFun i := (⟨N/4+i.1.val,by omega⟩,⟨N/4+i.2.val,by omega⟩)
  inj' := by
    intro i j h
    simp only [Prod.mk.injEq,Fin.mk.injEq,add_right_inj] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

lemma sub_middle (hk : 0<K) (hN : 8≤N) (i : Site (N/4)) :
    (N:ℝ)^2 * (1/8) * (1/1024) / cost K ≤ sub N K (pt (0,part N i)) := by
  have hv := i.1.isLt
  have hw := i.2.isLt
  rw [sub,pt_head]
  apply div_le_div_of_nonneg_right _ (cost_pos hk).le
  rw [show (part N i).1.val = N/4+i.1.val from rfl,
    show (part N i).2.val = N/4+i.2.val from rfl]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (along_start _ (by omega) (by omega)
      (by omega) hk) (sq_nonneg _))
    (across_middle _ (by omega) (by omega) (by omega)) (by norm_num)
    (mul_nonneg (sq_nonneg _) (le_max_left _ _))

def low (K : ℝ) := 1/524288/cost K
lemma low_pos (hk : 0<K) : 0 < low K := div_pos (by norm_num) (cost_pos hk)

theorem sub_sum (hk : 0<K) (hN : 8≤N) :
    low K * ((N:ℝ)^2)^2 ≤ ∑ i : Site N, sub N K (pt (0,i)) := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.map (part N)))
    (fun i _ _ => sub_nn hk N (pt (0,i))))
  rw [sum_map]
  apply le_trans _ (sum_le_sum (fun i _ => sub_middle hk hN i))
  simp only [sum_const,card_univ,Site,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul]
  have hc : (N:ℝ) ≤ 8*((N/4:ℕ):ℝ) := by
    exact_mod_cast (show N ≤ 8*(N/4) by omega)
  have ht := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) N) hc 2
  have hp := cost_pos hk
  unfold low
  field_simp
  linarith only [ht]

variable {ι : Type} [Fintype ι] {B : RealBox ι} {I : ι → Prop}
  {e : Tiles N ≃ Subtype I} {d : ℝ}

theorem Model.low (hm : Model B I d τ e) (h : B.Grounded) (hd : 0 < d)
    (ht : 0 < τ) (hs : τ ≤ (mesh N)^2) (hn : 8≤N) :
    Tube.low (stiffness d) * ((N:ℝ)^2)^2 ≤ rod e 0 (res B I (rod e 12)) := by
  have hk : 0 < stiffness d := by unfold stiffness; positivity
  have hw : ∀i : Tiles N, sub N (stiffness d) (pt i) ≤ response B e 12 (pt i) := by
    apply ordered hk ht
    · intro i
      rw [hm.poisson h]
      exact sub_le hk (by omega) hs i
    intro p _ _ _ _ hp
    rw [response_out B e 12 p hp,sub_zero hk (by omega) hp]
  rw [rod_res]
  exact (sub_sum hk hn).trans (sum_le_sum fun i _ => hw (0,i))
end Debye.Tube
