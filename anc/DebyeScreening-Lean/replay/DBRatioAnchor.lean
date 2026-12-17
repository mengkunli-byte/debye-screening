import DBRatioPointSeries
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid.Anchor
open Onsager

variable {n k : ℕ} {d q a z bK H L R : ℝ}
variable {ρ : Measure (Heights n)}

def costs (ρ : Measure (Heights n)) (A V : ℝ) (i : Site n) (k : ℕ) :=
  ∑ s : Fin (k+1) → Bool, ∑ j : Fin (k+1) → Site n, |gain A V i s j| * ‖drum s j ρ‖

variable [IsProbabilityMeasure ρ]

theorem strike_norm (A V : ℝ) (i : Site n) (k : ℕ) (θ : Heights n) :
    ‖strike ρ A V i k θ‖ ≤ costs ρ A V i k := by
  rw [strike_formula]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => (norm_sum_le _ _).trans ?_)
  simp only [norm_mul,Complex.norm_real,phase_norm,mul_one,Real.norm_eq_abs]
  exact le_rfl

theorem strike_change (A V : ℝ) (i : Site n) (k : ℕ)
    {θ φ : Heights n} {δ : ℝ} (h : ∀ i, |θ i - φ i| ≤ δ) :
    ‖strike ρ A V i k θ - strike ρ A V i k φ‖ ≤
      (2*(↑(k+1:ℕ):ℝ)*δ)*costs ρ A V i k := by
  rw [strike_formula,strike_formula,←sum_sub_distrib,costs,mul_sum]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun s _ => ?_
  rw [←sum_sub_distrib,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [←sub_mul,←mul_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (angle_gap h s j) (abs_nonneg _))
      (norm_nonneg _)).trans_eq (by ring)

def withPeak (i : Site n) (r : Fin (k+1)) (y : Site n) :=
  if r = 0 then (if y = i then (1:ℝ) else 0) else siteMass y

lemma withPeak_graph (i : Site n) (hq : 0 ≤ q) (he : q < 1) (hn : 0 < n) :
    GraphControl (withPeak (k:=k) i)
      (fun l => if l = 0 then walls q i else rowCost q + 1)
      {0} (walls q) (kernel q) := by
  have ht := (mesh_rows hq he hn).fixed (0 : Fin (k+1)) i
  simpa only [show withPeak (k:=k) i = (fun l => if l = 0 then
    (fun v => if v=i then (1:ℝ) else 0) else siteMass) by
      funext l v; by_cases h : l=0 <;> simp [withPeak,h]] using ht

lemma peak_sum (i : Site n) (hd : 0 < d) (hq : d < q) (he : q < 1) (hn : 0 < n)
    (hR : walls q i ≤ R) :
    (∑ j : Fin (k+1) → Site n,weights (withPeak i) j *
      (majorant (walls q) (kernel q) j)^(d/q)) ≤
      coeff ((rowCost q + 1 + R)^(d/q)) (d/q) (k+1) := by
  have hp := hd.trans hq
  have hr := withPeak_graph (k:=k) i hp.le he hn
  have ht := hr.root (div_nonneg hd.le hp.le) ((div_lt_one hp).mpr hq).le
  have hh := rowCost_pos he
  have hw := (wall_ge q i).trans hR
  have h₁ : 0 ≤ R := zero_le_one.trans hw
  apply ht.trans
  rw [Fintype.card_fin,coeff,mul_comm,←rpow_pow (show 0 ≤ rowCost q+1+R by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (mul_nonneg (prod_nonneg (fun i _ => hr.Cnn i)) (by positivity)) ?_ (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← show (∏ _ : Fin (k+1),(rowCost q + 1 + R)) = (rowCost q+1+R)^(k+1) by simp]
  refine prod_le_prod₀ (fun i _ => hr.Cnn i) fun i _ => ?_
  split <;> linarith

end Debye.Grid.Anchor
