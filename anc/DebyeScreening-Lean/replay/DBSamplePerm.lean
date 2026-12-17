import DBSampleTwelve

/-! Sampling without replacement. Compare the unconditioned moment with that
on injections. At least half of all words are injections in the stated range. -/
noncomputable section
open Finset MeasureTheory Equiv
namespace Debye.Sampling

variable {n k : ℕ}

lemma enough_injections (hn:0<n) (h : (2*n)^2 ≤ k) :
    (Fintype.card (Fin n → Fin k) : ℝ) ≤ 2*(Fintype.card (Fin n ↪ Fin k):ℝ) := by
  have hnk : n ≤ k := by nlinarith
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have h1 : (2*(n:ℝ))^2 ≤ k := by exact_mod_cast h
  have h2 : (n:ℝ) ≤ k := by exact_mod_cast hnk
  have h3 : (0:ℝ) < k := by positivity
  have h4 : -2 ≤ - (n:ℝ) / k := by
    rw [le_div_iff₀ h3]
    linarith
  have h5 : (1:ℝ) / 2 ≤ 1 + (n:ℝ) * (- (n:ℝ) / k) := by
    field_simp
    nlinarith
  have h6 := h5.trans (one_add_mul_le_pow h4 n)
  rw [←div_self h3.ne',←add_div,div_pow,←sub_eq_add_neg,le_div_iff₀ (by positivity),div_self h3.ne'] at h6
  rw [Fintype.card_fun,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
  calc
    _ ≤ 2 * ((k:ℝ)-n)^n := by linarith only [h6]
    _ = 2 * (↑((k-n)^n):ℝ) := by rw [Nat.cast_pow, Nat.cast_sub hnk]
    _ ≤ _ := by
      have hg := le_trans (Nat.pow_le_pow_left (show k - n ≤ k + 1 - n by omega) n)
        (Nat.pow_sub_le_descFactorial k n)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hg) (by positivity)

lemma perms_eq (F : (Fin n → Fin k) → ℝ) (f g : Fin n ↪ Fin k) :
    (∑ σ: Perm (Fin k), F (fun i => σ (f i))) =
      (∑ σ: Perm (Fin k), F (fun i => σ (g i))) := by
  obtain ⟨τ,hτ⟩ := Perm.exists_extending_pair g f g.injective f.injective
  rw [← Equiv.sum_comp (Equiv.mulRight τ) (fun σ : Perm (Fin k) => F (fun i => σ (g i)))]
  change _ = ∑ σ:Perm (Fin k), F (fun i => σ (τ (g i)))
  simp only [hτ]

lemma perms_le (F : (Fin n → Fin k) → ℝ) (hF : ∀ f,0 ≤ F f) (f : Fin n ↪ Fin k) :
    (Fintype.card (Fin n ↪ Fin k):ℝ) * (∑ σ: Perm (Fin k), F (fun i => σ (f i))) ≤
      (Fintype.card (Perm (Fin k)):ℝ) * ∑ w,F w := by
  have he (σ : Perm (Fin k)) :
      (∑ g : Fin n ↪ Fin k, F (fun i => σ (g i))) ≤ ∑ w,F w := by
    let e : (Fin n ↪ Fin k) ↪ (Fin n → Fin k) :=
      ⟨fun g i => σ (g i),fun g h H => Function.Embedding.ext
        (fun i => σ.injective (congrFun H i))⟩
    change (∑ g, F (e g)) ≤ _
    rw [←sum_map univ e F]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hF i)
  have hm := sum_le_sum (s:=univ) (fun σ _ => he σ)
  rw [sum_comm,sum_const,card_univ,nsmul_eq_mul] at hm
  simp_rw [fun g => perms_eq F g f] at hm
  simpa only [sum_const,card_univ,nsmul_eq_mul] using hm

theorem twelve_perm {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (n k : ℕ) (hn : 0 < n) (h : (2*n)^2 ≤ k) [IsProbabilityMeasure μ] (X : Fin k → Ω → ℝ)
    {C : ℝ} (hX : ∀ i, Measurable (X i))
    (hi : ∀ i, Integrable (fun x => (X i x)^12) μ)
    (hh : ∀ i, (∫ x, (X i x)^12 ∂μ) ≤ C) :
    (∑ w : Perm (Fin k), ∫ x,(delta X (fun i : Fin n => w (Fin.castLE (by nlinarith) i)) x)^12 ∂μ) /
      (Fintype.card (Perm (Fin k)):ℝ) ≤ 2*twelveCost*C/(n:ℝ)^6 := by
  have hk : 0 < k := by nlinarith
  have : NeZero k := ⟨hk.ne'⟩
  let F : (Fin n → Fin k) → ℝ := fun w => ∫ x,(delta X w x)^12 ∂μ
  let f := Fin.castLEEmb (show n ≤ k by nlinarith)
  let S := ∑ σ : Perm (Fin k), F (fun i => σ (f i))
  have hF : ∀ w, 0 ≤ F w := fun _ => integral_nonneg (fun _ => even12.pow_nonneg _)
  have hs : 0 ≤ S := sum_nonneg (fun _ _ => hF _)
  have hp := perms_le F hF f
  refine le_trans (b:=2*((∑ w,F w)/(Fintype.card (Fin n → Fin k):ℝ))) ?_
    ((mul_le_mul_of_nonneg_left (twelve n hn X hX hi hh) (by positivity : (0:ℝ) ≤ 2)).trans
      (le_of_eq (by ring)))
  change S / _ ≤ _
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
   _ ≤ S * (2 * (Fintype.card (Fin n ↪ Fin k):ℝ)) :=
     mul_le_mul_of_nonneg_left (enough_injections hn h) hs
   _ = 2*((Fintype.card (Fin n ↪ Fin k):ℝ)*S) := by ring
   _ ≤ _ := (mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ 2)).trans
     (le_of_eq (by ring))

end Debye.Sampling
