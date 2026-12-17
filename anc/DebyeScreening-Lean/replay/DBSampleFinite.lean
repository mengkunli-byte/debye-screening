import DBSampleCount

/-! A deterministic sampling inequality, with a dimension-free constant. -/
noncomputable section
open Finset
namespace Debye.Sampling
variable {κ : Type} [Fintype κ] [Nonempty κ] {n : ℕ}

lemma even12 : Even (12:ℕ) := ⟨6,rfl⟩

lemma avg_pow (a : κ → ℝ) :
    ((∑ i,a i)/(Fintype.card κ:ℝ))^12 ≤ (∑ i,(a i)^12)/(Fintype.card κ:ℝ) := by
  let w : ℝ := (Fintype.card κ:ℝ)⁻¹
  have hw : ∑ _i : κ, w = (1:ℝ) := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hu := (convexOn_pow (𝕜:=ℝ) 12).map_sum_le (p:=fun i => |a i|)
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card κ))) hw
    (fun i _ => Set.mem_Ici.mpr (abs_nonneg (a i)))
  simp only [smul_eq_mul,even12.pow_abs,←div_eq_inv_mul,←sum_div] at hu
  rw [← even12.pow_abs ((∑ i,a i)/(Fintype.card κ:ℝ)),abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
  exact le_trans (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)) _) hu

lemma sub12 (a b : ℝ) : (a-b)^12 ≤ 2^12*(a^12+b^12) := by
  rw [←even12.pow_abs (a-b)]
  have hv : max |a| |b| ^ 12 ≤ a^12+b^12 := by
    rcases le_total |a| |b| with ha|ha
    · rw [max_eq_right ha,even12.pow_abs]
      exact le_add_of_nonneg_left (even12.pow_nonneg _)
    · rw [max_eq_left ha,even12.pow_abs]
      exact le_add_of_nonneg_right (even12.pow_nonneg _)
  have hh : |a-b| ≤ 2*max |a| |b| :=
     (abs_sub _ _).trans (by linarith [le_max_left |a| |b|,le_max_right |a| |b|])
  have hu := pow_le_pow_left₀ (abs_nonneg _) hh 12
  rw [mul_pow] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left hv (by positivity))

lemma center_power (a : κ → ℝ) :
    (∑ i, (a i - (∑ j,a j)/(Fintype.card κ:ℝ))^12) ≤ 2^13*∑ i,(a i)^12 := by
  refine le_trans (sum_le_sum fun i _ => sub12 (a i) ((∑ j,a j)/(Fintype.card κ:ℝ))) ?_
  rw [←mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  have hs := (le_div_iff₀' (by positivity : (0:ℝ)<Fintype.card κ)).mp (avg_pow a)
  linarith only [hs]

lemma product_power (a : Fin 12 → ℝ) :
    (∏ t, a t) ≤ ∑ t,(a t)^12 := by
  obtain ⟨t,ht,h⟩ := exists_max_image univ (fun j => |a j|) univ_nonempty
  refine (le_abs_self _).trans ?_
  rw [abs_prod]
  refine le_trans (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi => h i hi)) ?_
  rw [prod_const,card_univ,Fintype.card_fin,even12.pow_abs]
  exact single_le_sum (f:=fun j => a j ^ 12) (fun j _ => even12.pow_nonneg _) ht

lemma sample_power (a : κ → ℝ) (hz : ∑ i,a i=0) :
    (∑ w : Fin n → κ, (∑ j,a (w j))^12) ≤
      (6:ℝ)^12 * (n:ℝ)^6 * (12*(Fintype.card κ:ℝ)^(n-1)*∑ i,(a i)^12) := by
  have hu (j : Fin n) :
      (∑ w : Fin n → κ, (a (w j))^12) = (Fintype.card κ:ℝ)^(n-1) * ∑ i,(a i)^12 := by
    simpa only [Fintype.piFinset_univ,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
      using Fintype.sum_piFinset_apply (fun i => (a i)^12) univ j
  have hw (f : Fin 12 → Fin n) :
      (∑ w : Fin n → κ, ∏ t,a (w (f t))) ≤ 12*(Fintype.card κ:ℝ)^(n-1)*∑ i,(a i)^12 := by
    refine le_trans (sum_le_sum (fun w _ => product_power (fun t => a (w (f t))))) ?_
    rw [sum_comm]
    simp only [hu,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    exact le_of_eq (by ring)
  simp_rw [Fintype.sum_pow (n:=12)]
  rw [sum_comm,←sum_subset (subset_univ (repeats n))
    (fun f _ hn => cancel_singleton a hz f hn)]
  refine le_trans (sum_le_card_nsmul _ _ _ (fun f _ => hw f)) ?_
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast repeat_count n
  · exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => even12.pow_nonneg _)

end Debye.Sampling
