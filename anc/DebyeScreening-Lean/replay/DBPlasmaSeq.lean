import DBPlasmaPair

/-! Absolute double expansion reduced to a single series.  Fixed signs
shift the diagonal; erasing labels exactly cancels falling factorials. -/

open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.Plasma

variable {d z : ℝ} {q : Square} {μ : Law} {F : Sample → ℂ} {p m : ℕ} {S : ℂ}

def DoubleSum (μ : Law) (q : Square) (z : ℝ) (F : Sample → ℂ) (S : ℂ) : Prop :=
  HasSum (fun x : ℕ × ℕ => coef z x.1 x.2 * ∫ a, mon q x.1 x.2 a * F a ∂μ) S

lemma Carries.shifted (h : Carries q p m F) (hB : Bare d q μ)
    (hs : DoubleSum μ q z F S) (c : ℂ) {T : ℕ → ℂ}
    (h0 : ∀ k, k < max p m → T k = 0)
    (he : ∀ k, max p m ≤ k →
      T k = c * (coef z (k-p) (k-m) * ∫ a, mon q (k-p) (k-m) a * F a ∂μ)) :
    HasSum T (c*S) := by
  let e (l : ℕ) : ℕ × ℕ := (l+max p m-p,l+max p m-m)
  have hi : Function.Injective e := by
    intro i j hij
    have h₁ := congrArg Prod.fst hij
    dsimp [e] at h₁
    omega
  have hnot : ∀ x ∉ Set.range e, coef z x.1 x.2 * (∫ a, mon q x.1 x.2 a * F a ∂μ) = 0 := by
    rintro ⟨i,j⟩ hn
    have hne : i+p ≠ j+m := by
      intro heq
      exact hn ⟨i+p-max p m, Prod.ext (by dsimp [e]; omega) (by dsimp [e]; omega)⟩
    dsimp only
    rw [h.off hB i j hne, mul_zero]
  rw [← hasSum_nat_add_iff' (max p m), sum_eq_zero (fun i hi => h0 i (mem_range.mp hi)), sub_zero]
  exact (((hi.hasSum_iff hnot).mpr hs).mul_left c).congr_fun
    (fun i => he _ (by omega))

def weight (z : ℝ) (k : ℕ) : ℂ := (((z/2)^(2*k)/(k.factorial:ℝ)^2 : ℝ) : ℂ)

lemma diagonal (z : ℝ) (k : ℕ) : weight z k = coef z k k := by
  unfold weight coef half
  push_cast
  rw [mul_comm 2 k,pow_mul,← div_pow,sq]

lemma Bare.normal (h : Bare d q μ) (Z : ℝ) (hs : DoubleSum μ q z (fun _ => 1) (↑Z)) :
    Normalizer d z q Z := by
  refine ⟨h.int,Complex.hasSum_ofReal.mp ?_⟩
  rw [← one_mul (Z:ℂ)]
  refine (carries_empty q).shifted h hs _ (by simp) ?_
  intro k _
  have he : (↑(term d z q k) : ℂ) = weight z k * ↑(∫ x in config q k, density d k x) := by
    simp [weight,term]
  rw [he, diagonal]
  simp only [one_mul, tsub_zero,mul_one,h.empty]

lemma coef_left (z : ℝ) (i j : ℕ) (hi : 0 < i) :
    coef z i j * (i:ℂ) = half z * coef z (i-1) j := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  simp only [coef,Nat.succ_sub_one,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  have hl : (l.succ : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  field_simp

lemma coef_right (z : ℝ) (i j : ℕ) (hj : 0 < j) :
    coef z i j * (j:ℂ) = half z * coef z i (j-1) := by
  have h : ∀ i j, coef z i j = coef z j i := fun _ _ => mul_comm _ _
  rw [h i j, coef_left z j i hj, h (j-1) i]

lemma coef_one (z : ℝ) (s : Bool) (k : ℕ) (hk : 0 < k) :
    weight z k * (k:ℂ) = half z * coef z (k-plus s) (k-minus s) := by
  rw [diagonal]
  cases s
  · exact coef_right _ _ _ hk
  · exact coef_left _ _ _ hk

lemma coef_two (z : ℝ) (s t : Bool) (k : ℕ)
    (hk : max (plus s+plus t) (minus s+minus t) ≤ k) :
    weight z k * (k:ℂ) * ((k - if s = t then 1 else 0 : ℕ) : ℂ) =
    half z ^ 2 * coef z (k-(plus s+plus t)) (k-(minus s+minus t)) := by
  cases s <;> cases t <;> simp [plus,minus] at hk ⊢
  all_goals rw [diagonal, sq, mul_assoc (half z)]
  · rw [coef_right _ _ _ (by omega), mul_assoc, coef_right _ _ _ (by omega)]
    simp [Nat.sub_sub]
  · rw [coef_right _ _ _ (by omega), mul_assoc, coef_left _ _ _ (by omega)]
  · rw [coef_left _ _ _ (by omega), mul_assoc, coef_right _ _ _ (by omega)]
  · rw [coef_left _ _ _ (by omega), mul_assoc, coef_left _ _ _ (by omega)]
    simp [Nat.sub_sub]

end Debye.Plasma
