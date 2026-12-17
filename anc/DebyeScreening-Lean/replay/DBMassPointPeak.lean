import DBMassPointBox
import DBRatioMean
import DBTubeMass
import DBSensorUniform
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Mass
open Grid RealBox Pins
variable {n k N : ℕ} {d A t : ℝ}

open Onsager Anchor

lemma mass_majorant (hN : 0 < N) (hd : 0 < d) {q : ℝ} (hq : 0 < q)
    (ht : 0 < t) (ht' : t ≤ (mesh N)^2) (A bK : ℝ) :
    BareMajorant (box N d A t .D).bare.law 0 (mesh N) d bK (walls q) (kernel q)
      (Real.exp (bK/2)*Shell.baseCost d 1 (Shell.massiveMargin d)) (d/q) := by
  intro k s x
  let B := box N d A t .D
  have hg : B.Grounded := grounded _ _ _ _ _ hd ht.le (Or.inl rfl)
  let v := (2*d) • Shell.together s x
  let a := arraySource 0 (mesh N) (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 s x
  have hh := (B.dualVar_isLUB hg (source a)).1 ⟨v,rfl⟩
  rw [source_apply,with_mass] at hh
  have hv : 2*(d*Shell.lengthSum x - Shell.massiveMargin d*k) ≤ B.dualVar (source a) :=
    (Shell.massive_variational s x hN hd 0 (mesh N)).trans
      ((sub_le_sub_left (add_le_add_right (mul_le_mul_of_nonneg_right ht'
        (by positivity : 0 ≤ ∑ i,(v i)^2)) _) _).trans hh)
  rw [charArray_bare _ hg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    amplitude,mul_pow,mul_pow,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Shell.variance_to_arrows x hd hq (by unfold mesh; positivity) zero_lt_one
      (unit_scale hN).ge hv) (by positivity)

lemma center_peak (hN : 0<N) (hd : 0<d) {q : ℝ} (hdq : d<q) (hq : q<1) :
    Peak (middle hN) (mesh N) d q := by
  have h := unit_scale hN
  have hu (l : ℕ) (hl : N ≤ 2*(l+1)) : unitPower q N l ≤ 2 := by
    unfold unitPower
    refine (Real.rpow_le_rpow (by positivity) ?_ (hd.trans hdq).le).trans
      (Real.rpow_le_self_of_one_le (by norm_num) hq.le)
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hl
  refine ⟨hd,hdq,hq,by unfold mesh;positivity,h.ge.trans' (by norm_num),h.le,?_⟩
  have ha := hu (Nat.dist 0 (N/2)) (by unfold Nat.dist; omega)
  have hb := hu (Nat.dist (N-1) (N/2)) (by unfold Nat.dist; omega)
  simp only [walls,Onsager.side,Onsager.axis,middle]
  linarith

section
variable {a q C : ℝ} {i : Site n} {ρ : Measure (Heights n)} [IsProbabilityMeasure ρ]

def total (d q z C : ℝ) :=
  2 * (1+|z|) * C * (rowCost q+1+10)^(d/q)

lemma total_pos (d z : ℝ) (hq : q<1) (hc : 0<C) : 0 < total d q z C := by
  have := rowCost_pos hq
  unfold total
  positivity

variable (h : Peak i a d q) (bK : ℝ) (hc : 0<C)
  (hb : BareMajorant ρ 0 a d bK (walls q) (kernel q) C (d/q))
include hc hb h

omit [IsProbabilityMeasure ρ] in
lemma pay_cost (z : ℝ) (k : ℕ) :
    costs ρ (act d z bK a) (amplitude d bK a) i k ≤
      coeff (total d q z C) (d/q) (k+1) := by
  have hp := h.pos.trans h.margin
  have hn : 0 < n := Fin.pos i.1
  have hr := withPeak_graph (k:=k) i hp.le h.upper hn
  have hs (s : Fin (k+1) → Bool) :
      (∑ j : Fin (k+1) → Site n, |gain (act d z bK a) (amplitude d bK a) i s j| *
        ‖drum s j ρ‖) ≤
      (1+|z|)^(k+1) * C ^ (k+1) *
        coeff ((rowCost q+1+10)^(d/q)) (d/q) (k+1) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (peak_sum i h.pos h.margin h.upper hn h.walls_le) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [gain,Finset.abs_prod,drum_grid s j a]
    apply (mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun r _ => tick_le z bK d h.step h.outer i r (s r) (j r))) (norm_nonneg _)).trans
    simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    rw [mul_comm (amplitude _ _ _ ^ _),mul_assoc]
    apply (mul_le_mul_of_nonneg_left (hb s j) (mul_nonneg (by positivity)
      (prod_nonneg (fun r _ => hr.nn r _)))).trans_eq
    unfold Onsager.weights
    ring
  apply (sum_le_sum (s:=univ) (fun s _ => hs s)).trans
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  simp only [coeff,total,mul_pow]
  exact le_of_eq (by ring)



omit [IsProbabilityMeasure ρ] in
lemma pay_asc (z : ℝ) (k : ℕ) :
    (k.factorial:ℝ)⁻¹ * (2*(↑(k+1:ℕ):ℝ) *
      costs ρ (act d z bK a) (amplitude d bK a) i k) ≤
      env (total d q z C) (d/q) k :=
  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pay_cost h bK hc hb z k) (by positivity))
    (by positivity)).trans (env_le (total_pos d z h.upper hc).le _ _)

lemma pay_lifted (z : ℝ) (θ : Heights n) (k : ℕ) :
    ‖(k.factorial:ℝ)⁻¹ •
      strike ρ (act d z bK a) (amplitude d bK a) i k θ‖ ≤
      env (total d q z C) (d/q) k := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply le_trans _ (pay_asc h bK hc hb z k)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (strike_norm _ _ i k θ).trans
    (le_mul_of_one_le_left (by unfold costs;positivity) (by push_cast; linarith))

theorem pay_bound (z : ℝ) (θ : Heights n) :
    ‖mean ρ (act d z bK a) (amplitude d bK a) i θ‖ ≤ ∑' k,env (total d q z C) (d/q) k := by
  have hs := env_summable (total_pos d z h.upper hc).le
    ((div_lt_one (h.pos.trans h.margin)).mpr h.margin)
  have ht := Summable.of_norm_bounded hs (pay_lifted h bK hc hb z θ)
  rw [series]
  exact (norm_tsum_le_tsum_norm ht.norm).trans (ht.norm.tsum_le_tsum (pay_lifted h bK hc hb z θ) hs)


end
end Debye.Mass
