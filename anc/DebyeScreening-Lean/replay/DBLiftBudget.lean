import DBLiftCount

/-! Deterministic witness charging for magnitudes and localization errors. -/
noncomputable section
open Finset
open scoped Classical
namespace Debye.Lift
open Grid Cross
variable {m : ℕ} {i : Site m} {d : Data m} {C : Finset Cell}

def witnessCost (B : ℝ) (d : Data m) (i : Site m) :=
  ∑ C ∈ candidates i, Real.exp (B*load d C - B/8*C.card)

lemma max_load (hC : C ∈ defects i d)
    (h : ∀ U ∈ defects i d, load d U ≤ load d C) (l : ℕ) :
    |(R d i : ℝ)| + |(Rl d i l : ℝ)| ≤ Real.exp (20100*(load d C:ℝ)) := by
  let M : ℝ := load d C
  have hC1 := (mem_filter.mp hC).2
  have hC2 := card_pos.mpr (mem_animals.mp (mem_filter.mp (mem_filter.mp hC).1).1).2.1
  have hp : 1 ≤ M := by unfold M; exact_mod_cast (by omega : 1 ≤ load d C)
  have hs : ((defects i d).card:ℝ) ≤ 2*Real.exp (20000*M) := by
    have hc : ∑ U ∈ defects i d, Real.exp (-5000*U.card) ≤ 2 := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) ?_
      · intro U _ _; positivity
      · exact candidate_sum i le_rfl
    calc
      _ = ∑ _U ∈ defects i d, (1:ℝ) := by simp
      _ ≤ ∑ U ∈ defects i d, Real.exp (-5000*U.card) * Real.exp (20000*M) := by
        apply sum_le_sum
        intro U hU
        rw [←Real.exp_add,Real.one_le_exp_iff]
        have hh : (U.card:ℝ) ≤ 4*M := by
          unfold M; exact_mod_cast le_trans (mem_filter.mp hU).2 (Nat.mul_le_mul_left 4 (h U hU))
        linarith
      _ ≤ _ := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
  have hk : ((∑ U ∈ defects i d, 2*load d U:ℕ):ℝ) ≤ (defects i d).card*(2*M) := by
    have hh : (∑ U ∈ defects i d, 2*load d U) ≤ (defects i d).card*(2*load d C) := by
      simpa only [smul_eq_mul] using sum_le_card_nsmul (defects i d)
        (fun U => 2*load d U) (2*load d C) (fun U hU => Nat.mul_le_mul_left 2 (h U hU))
    unfold M; exact_mod_cast hh
  have hu (x : ℤ) (hx : x.natAbs ≤ ∑ U ∈ defects i d, 2*load d U) :
      |(x:ℝ)| ≤ 2*Real.exp (20000*M)*(2*M) := by
    have h' : |x| ≤ ((∑ U ∈ defects i d, 2*load d U : ℕ):ℤ) := by
      rw [←Int.natCast_natAbs]
      exact_mod_cast hx
    exact le_trans (by exact_mod_cast h') (hk.trans (mul_le_mul_of_nonneg_right hs (by linarith)))
  refine le_trans (add_le_add (hu _ (Rsize d i)) (hu _ (Rlsize d i l))) ?_
  change _ ≤ Real.exp (20100*M)
  rw [show 20100*M = 20000*M + 100*M by ring, Real.exp_add]
  have hm : 8*M ≤ Real.exp (100*M) := by linarith [Real.add_one_le_exp (100*M)]
  nlinarith [Real.exp_pos (20000*M)]

set_option maxHeartbeats 500000 in
lemma witness_budget (d : Data m) (i : Site m) (l p : ℕ) (hp : 0 < p)
    {B : ℝ} (hB : 100000*((p:ℝ)+1) ≤ B) :
    Real.exp (if R d i = Rl d i l then 0 else (l:ℝ)) *
    (|(R d i:ℝ)| + |(Rl d i l:ℝ)|)^p ≤ witnessCost B d i := by
  by_cases ht : (defects i d).Nonempty
  · obtain ⟨C,hC,h⟩ := exists_max_image _ (load d) ht
    let M : ℝ := load d C
    have hl : (if R d i = Rl d i l then 0 else (l:ℝ)) ≤ 16*M := by
      split
      · unfold M; positivity
      · rename_i hne
        obtain ⟨U,hU,hs⟩ := not_forall.mp (mt (stabilize d i l) hne) |>.imp
          fun _ => fun h' => not_imp.mp h'
        have hd := (mem_filter.mp hU).2
        have hm := h U hU
        unfold M; exact_mod_cast (show l ≤ 16 * load d C by omega)
    have hj : (C.card:ℝ) ≤ 4*M := by unfold M; exact_mod_cast (mem_filter.mp hC).2
    have hb : 0 ≤ B := by linarith [Nat.cast_nonneg (α:=ℝ) p]
    refine le_trans (mul_le_mul (Real.exp_le_exp.mpr hl)
      (pow_le_pow_left₀ (by positivity) (max_load hC h l) p) (by positivity)
        (Real.exp_pos _).le) ?_
    rw [←Real.exp_nat_mul,←Real.exp_add]
    unfold witnessCost
    refine le_trans (b:=Real.exp (B*load d C-B/8*C.card)) ?_
      (single_le_sum (s:=candidates i) (f:=fun U => Real.exp (B*load d U-B/8*U.card)) (fun U _ => (Real.exp_pos _).le) (mem_filter.mp hC).1)
    rw [Real.exp_le_exp]
    have hp0 : 0 ≤ (p:ℝ) := Nat.cast_nonneg _
    have hm : 0 ≤ M := Nat.cast_nonneg _
    change 16*M + p*(20100*M) ≤ B*M-B/8*C.card
    nlinarith only [mul_le_mul_of_nonneg_right hB hm,mul_nonneg hp0 hm,hm,
      mul_le_mul_of_nonneg_left hj hb]
  · have h := not_nonempty_iff_eq_empty.mp ht
    have h₁ : R d i = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero
      (by simpa [h] using Rsize d i))
    have h₂ : Rl d i l = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero
      (by simpa [h] using Rlsize d i l))
    simp only [h₁,h₂,Int.cast_zero,abs_zero,zero_add,zero_pow hp.ne',mul_zero]
    exact sum_nonneg fun _ _ => (Real.exp_pos _).le

end Debye.Lift
