import DBPinEstimate

/-! Susceptibility of the common mode conditional on at least one
observed row. This is the only place where a sampled anchor is used
to choose the integer lift. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid.Pool
open RealBox Shell Pins SquareBlock Sampling
variable {n k m l : ℕ} {d z bK C A : ℝ} (P : Pool m n k)

lemma mean_translation (x : Heights m) (hm : 0 < m) (c : ℝ) :
    fullMean (fun i => x i+c) = fullMean x + c := by
  simp only [fullMean,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  field_simp

lemma period_mse (p : Site m) (hd : 0 < d) (ha : 0 ≤ A)
    {H : Finset (Site m)} (a : Site m) (hp : a∈H)
    (u : Heights m) (g : Heights m → ℝ) (hg : Measurable g)
    (hH : ∀ x y : Heights m,(∀ i∈H,x i=y i) → g x=g y)
    (hper : ∀ x : Heights m,∀ k : ℤ,fieldSum u (fun i => x i+2*Real.pi*k) -
      g (fun i => x i+2*Real.pi*k) = fieldSum u x - g x)
    (hi : Integrable (fun x => (fieldSum u x-g x)^2) (freeLaw p d A)) :
    (∫ x,(fieldSum u (wipe H x))^2 ∂(ground (Grid.box m d A 0 .N) H).law) ≤
      ∫ x,(fieldSum u x-g x)^2 ∂freeLaw p d A := by
  rw [freeLaw_eq p a hd] at hi ⊢
  have he (x : Heights m) : source u x = fieldSum u x := by rw [source_apply];rfl
  simpa only [he] using orac hd ha a hp (source u) g hg hH
    (by simpa only [he] using! hper) (by simpa only [he] using! hi)

def resid (d z bK : ℝ) (n : ℕ) (H : Finset (Site m)) :=
  ∫ x,(fullMean (wipe H x))^2 ∂(ground (Grid.box m d (rowAct d z bK n) 0 .N) H).law

def forecast (p : Site m) (d z bK C : ℝ) (w : Fin l → Fin k) :=
  512 * ((C/(k:ℝ) + (2/stiffness d + 2*C)/k) +
        ∫ x,(delta P.shift w x)^12 ∂freeLaw p d (rowAct d z bK n))

theorem forecast_valid (p : Site m) (hd : 0 < d) (ha : 0 ≤ rowAct d z bK n)
    (hc : 0 ≤ C) (h : SLoss d z bK C) (hn : 16 ≤ n)
    (w : Fin l → Fin k) (hl : 0 < l) (H : Finset (Site m))
    (hw : ∀ j,P.seen (w j) ⊆ H) :
    resid d z bK n H ≤ P.forecast p d z bK C w := by
  have hm := p.1.pos
  obtain ⟨q,hq⟩ := P.seen_ne (w ⟨0,hl⟩)
  obtain ⟨hi,hs⟩ := P.learn p hd ha hc h hn w hl
  refine le_trans ?_ hs
  have he := period_mse p hd ha q (hw _ hq) (whole m).vec (P.estimate w) (P.estimate_meas w)
    (P.estimate_seen w hw) (by
      intro x j
      rw [whole_read,whole_read,mean_translation x hm,P.estimate_period w hl]
      ring) (by simpa only [whole_read] using hi)
  simpa only [whole_read,resid] using! he

def blockPrice (d C : ℝ) := 512*(3*C+2/stiffness d+2*twelveCost*segmentPrice d C)

lemma blockPrice_pos (hd : 0 < d) (hc : 0 ≤ C) : 0 < blockPrice d C := by
  have h₁ := segmentPrice_pos hd hc
  have h₂ := twelveCost_pos
  have h₃ : 0 < stiffness d := by unfold stiffness;positivity
  unfold blockPrice
  positivity

def take (h : l ≤ k) (w : Equiv.Perm (Fin k)) (i : Fin l) := w (Fin.castLE h i)

theorem forecast_le (p : Site m) (hd : 0 < d) (ha : 0 ≤ rowAct d z bK n)
    (hc : 0 ≤ C) (h : SLoss d z bK C) (hn : 16 ≤ n)
    (hl : 0 < l) (hk : (2*l)^2 ≤ k) :
    (∑ w : Equiv.Perm (Fin k),P.forecast p d z bK C (take (show l≤k by nlinarith) w)) /
      (Fintype.card (Equiv.Perm (Fin k)):ℝ) ≤ blockPrice d C * (1/(k:ℝ)+1/(l:ℝ)^6) := by
  have := freeLaw_prob p hd (rowAct d z bK n)
  have h₁ := P.shift_moment p hd ha hc h hn
  have he := twelve_perm l k hl hk P.shift P.shift_meas (fun i => (h₁ i).1)
    (fun i => (h₁ i).2)
  have hn : 0 < (Fintype.card (Equiv.Perm (Fin k)):ℝ) := by positivity
  simp only [forecast,←mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [mul_div_assoc,add_div,←mul_add,mul_div_cancel_left₀ _ hn.ne']
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by norm_num : (0:ℝ)≤512)).trans ?_
  have h₀ := segmentPrice_pos hd hc
  have h₂ := twelveCost_pos
  have h₃ : 0 < stiffness d := by unfold stiffness;positivity
  unfold blockPrice
  have h₄ : 0 ≤ (3*C+2/stiffness d)/(l:ℝ)^6 := by positivity
  have h₅ : 0 ≤ 2*twelveCost*segmentPrice d C/k := by positivity
  simp only [div_eq_mul_inv] at h₄ h₅ ⊢
  linarith only [h₄,h₅]

end Debye.Grid.Pool
