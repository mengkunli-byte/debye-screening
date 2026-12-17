import DBOnShell
open Real Finset
noncomputable section
namespace Debye.Shell
open Grid
variable {n R : ℕ}

/-- Squared Euclidean radius, cut off at one lattice unit. -/
def radiusSq (u v : ℕ) : ℝ := max 1 ((u:ℝ)^2+(v:ℝ)^2)

def trial (R : ℕ) (x y : Site n) : ℝ :=
  max 0 (Real.log R - Real.log (radiusSq (xgap x y) (ygap x y))/2)

lemma trial_diag (hR : 0 < R) (x : Site n) : trial R x x = Real.log R := by
  have hm : 0 ≤ log R := log_nonneg (by exact_mod_cast hR : (1:ℝ) ≤ R)
  simp [trial,xgap,ygap,radiusSq,max_eq_right hm]

lemma trial_nonneg (R : ℕ) (x y : Site n) : 0 ≤ trial R x y := le_max_left _ _

lemma trial_zero {x y : Site n} (hR : 0 < R) (h : R ≤ radius x y) : trial R x y = 0 := by
  have hh : ((R:ℝ)^2) ≤ radiusSq (xgap x y) (ygap x y) := by
    apply le_max_of_le_right
    have hh : (R:ℝ) ≤ max (xgap x y : ℝ) (ygap x y : ℝ) := by exact_mod_cast h
    rcases le_max_iff.mp hh with h₁|h₂
    · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by positivity) h₁ _) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h₂ _)
  have H := log_le_log (by positivity) hh
  rw [log_pow, Nat.cast_ofNat] at H
  exact max_eq_left (by linarith)

lemma trial_lt {x y : Site n} (hR : 0 < R) (h : trial R x y ≠ 0) :
    radius x y < R := lt_of_not_ge fun he => h (trial_zero hR he)

lemma clip_diff {A B C T : ℝ} (hc : 0 ≤ C) (h : (B-A)/2 ≤ C) :
    max 0 (T-A/2) - max 0 (T-B/2) ≤ C := by
  rw [sub_le_iff_le_add]
  apply max_le
  · exact add_nonneg hc (le_max_left _ _)
  · linarith [le_max_right 0 (T-B/2)]

lemma log_step {A B x : ℝ} (ha : 0 < A) (hb : 0 < B) (h : B-A ≤ 2*x) :
    (Real.log B - Real.log A)/2 ≤ x/A := by
  have ht := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at ht
  rw [le_div_iff₀ ha]
  rw [le_sub_iff_add_le,le_div_iff₀ ha] at ht
  linarith

lemma local_cost {u v w : ℕ} (hu : u ≤ w+1) (hw : w ≤ u+1) (R : ℕ) :
    |max 0 (Real.log R - Real.log (radiusSq u v)/2) -
      max 0 (Real.log R - Real.log (radiusSq w v)/2)| ≤
      ((u:ℝ)+8) / radiusSq u v := by
  let A := radiusSq u v
  let B := radiusSq w v
  have hA : 1 ≤ A := le_max_left _ _
  have hB : 1 ≤ B := le_max_left _ _
  have ha : 0 < A := by linarith
  have hb : 0 < B := by linarith
  have hux : (u:ℝ) ≤ (w:ℝ) + 1 := by exact_mod_cast hu
  have hwx : (w:ℝ) ≤ (u:ℝ) + 1 := by exact_mod_cast hw
  have hum := pow_le_pow_left₀ (by positivity) hux 2
  have hwm := pow_le_pow_left₀ (by positivity) hwx 2
  have ha' : (u:ℝ)^2 + (v:ℝ)^2 ≤ A := le_max_right _ _
  have hb' : (w:ℝ)^2 + (v:ℝ)^2 ≤ B := le_max_right _ _
  have h₁ : B - A ≤ 2*((u:ℝ)+8) := by
    rw [sub_le_iff_le_add]
    exact max_le (by linarith) (by linarith)
  have h₂ : A - B ≤ 2*(u:ℝ) := by
    rw [sub_le_iff_le_add]
    refine max_le (by linarith) ?_
    rcases le_total (u:ℝ) 1 with hh|hh
    · nlinarith
    · nlinarith
  have h₃ : (u:ℝ)^2 ≤ 4*B := by nlinarith [sq_nonneg ((w:ℝ)-1)]
  have hdiff : (u:ℝ)/B ≤ ((u:ℝ)+8)/A := by
    rw [div_le_div_iff₀ hb ha]
    nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg u)]
  have hc : 0 ≤ ((u:ℝ)+8)/A := by positivity
  apply abs_sub_le_iff.mpr
  exact ⟨clip_diff hc (log_step ha hb h₁),
    clip_diff hc ((log_step hb ha h₂).trans hdiff)⟩

lemma cost_nonneg (R : ℕ) (x y z : Site n) (hR : 0 < R)
    (h : step y z) (hn : ¬(0 < radius x y ∧ radius x y ≤ R)) :
    trial R x y = trial R x z := by
  by_cases hy : 0 < radius x y
  · have hh : R < radius x y := lt_of_not_ge (fun he => hn ⟨hy,he⟩)
    have hz : R ≤ radius x z := by
      simp only [radius,xgap,ygap,Nat.dist] at hh ⊢
      rcases h with ⟨e,t⟩|⟨e,t⟩ <;> omega
    rw [trial_zero hR hh.le,trial_zero hR hz]
  · have he : x = y := by
      simp only [radius,xgap,ygap,Nat.dist] at hy
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    subst y
    have hh : radiusSq (xgap x z) (ygap x z) = 1 := by
      rcases h with ⟨e,t⟩|⟨e,t⟩
      · have h₁ : xgap x z = 1 := by unfold xgap Nat.dist; omega
        have h₂ : ygap x z = 0 := by unfold ygap Nat.dist; omega
        norm_num [h₁,h₂,radiusSq]
      · have h₁ : xgap x z = 0 := by unfold xgap Nat.dist; omega
        have h₂ : ygap x z = 1 := by unfold ygap Nat.dist; omega
        norm_num [h₁,h₂,radiusSq]
    rw [trial_diag hR,trial,hh,log_one,zero_div,sub_zero,max_eq_right
      (log_nonneg (by exact_mod_cast hR))]

def costAt (R : ℕ) (x y : Site n) (u : ℕ) :=
  if 0 < radius x y ∧ radius x y ≤ R then
   (((u:ℝ)+8)/radiusSq (xgap x y) (ygap x y))^2 else 0

lemma costAt_nn (R : ℕ) (x y : Site n) (u : ℕ) : 0 ≤ costAt R x y u := by
  unfold costAt
  split
  · exact sq_nonneg _
  · exact le_rfl

lemma horizontal (hR : 0 < R) (x y z : Site n)
    (h : y.1.val+1 = z.1.val ∧ y.2.val=z.2.val) :
    (trial R x y - trial R x z)^2 ≤ costAt R x y (xgap x y) := by
  unfold costAt
  split_ifs with hi
  · have hx : ygap x y = ygap x z := by rw [ygap,ygap,h.2]
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    simp only [trial,← hx]
    apply local_cost <;> unfold xgap Nat.dist <;> omega
  · rw [cost_nonneg R x y z hR (Or.inl h) hi]
    simp

lemma vertical (hR : 0 < R) (x y z : Site n)
    (h : y.1.val = z.1.val ∧ y.2.val+1=z.2.val) :
    (trial R x y - trial R x z)^2 ≤ costAt R x y (ygap x y) := by
  unfold costAt
  split_ifs with hi
  · have hx : xgap x y = xgap x z := by rw [xgap,xgap,h.1]
    have hs (u v : ℕ) : radiusSq u v = radiusSq v u := by simp [radiusSq,add_comm]
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    simp only [trial,← hx, hs (xgap x y)]
    apply local_cost <;> unfold ygap Nat.dist <;> omega
  · rw [cost_nonneg R x y z hR (Or.inr h) hi]
    simp

lemma basic_bound {x y : Site n} (_h : 0 < radius x y) :
    (radius x y : ℝ)^2 ≤ (xgap x y : ℝ)^2 + (ygap x y : ℝ)^2 := by
  rcases le_total (xgap x y) (ygap x y) with hx|hx
  · rw [radius,max_eq_right hx]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [radius,max_eq_left hx]
    exact le_add_of_nonneg_right (sq_nonneg _)

lemma pair_price (R : ℕ) (x y : Site n) :
    costAt R x y (xgap x y) + costAt R x y (ygap x y) ≤ toll x y R := by
  unfold costAt toll
  split_ifs with h
  · let k : ℝ := radius x y
    let u : ℝ := xgap x y
    let v : ℝ := ygap x y
    let A := u^2 + v^2
    have hk : 1 ≤ k := by unfold k; exact_mod_cast h.1
    have hu : u ≤ k := by unfold u k radius; exact_mod_cast (le_max_left (xgap x y) (ygap x y))
    have hv : v ≤ k := by unfold v k radius; exact_mod_cast (le_max_right (xgap x y) (ygap x y))
    have hd : k^2 ≤ A := basic_bound h.1
    have hp : 0 < k := by linarith
    have hp' : 0 < A := by nlinarith
    have hs : radiusSq (xgap x y) (ygap x y) = A := max_eq_right (by nlinarith)
    have ha : A = (radius x y:ℝ)^2 + (low x y:ℝ)^2 := by
      rcases le_total (xgap x y) (ygap x y) with hx|hx
      · simp only [A,u,v,radius,low,max_eq_right hx,min_eq_left hx,add_comm]
      · simp only [A,u,v,radius,low,max_eq_left hx,min_eq_right hx]
    rw [hs,price,← ha,div_pow,div_pow,← add_div]
    have hl : (u+8)^2+(v+8)^2 ≤ A + 160*k := by unfold A; linarith
    apply (div_le_div_of_nonneg_right hl (sq_nonneg A)).trans
    rw [add_div,show A / A^2 = 1 / A by field_simp]
    apply add_le_add_right
    rw [div_le_div_iff₀ (sq_pos_of_pos hp') (pow_pos hp 3)]
    have he := pow_le_pow_left₀ (sq_nonneg k) hd 2
    change 160*k*k^3 ≤ 160*A^2
    nlinarith
  · simp

end Debye.Shell
