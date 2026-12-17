import DBMassPointPeak
import DBRatioMarginal
import DBRatioProxy

open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Mass
open Grid RealBox Pins
variable {n k N : ℕ} {d A t : ℝ}

open Onsager Anchor

lemma coeff_nonneg (B : RealBox (Site n)) (hg : B.Grounded) (ha : 0≤B.activity)
    (l : Module.Dual ℝ (Heights n)) (j : ℕ) :
    0 ≤ B.coef 0 l 0 j := by
  induction j generalizing l with
  | zero => rw [B.coef_zero _ _ _ hg,Real.cos_zero]; positivity
  | succ j ih =>
    rw [B.coef_succ _ _ _ hg]
    simp only [Pi.zero_apply,sub_zero,add_zero]
    exact sum_nonneg (fun i _ => mul_nonneg (div_nonneg (ha i) zero_le_two)
      (add_nonneg (ih _) (ih _)))

lemma mass_lower (B : RealBox (Site n)) (hg : B.Grounded) (ha : 0≤B.activity) :
    1 ≤ B.Z / B.bare.Z := by
  have := B.bare.prob hg
  have h := le_hasSum (B.cos_series hg 0) 0
    (fun j _ => div_nonneg (coeff_nonneg B hg ha _ j) (by positivity))
  simpa [coef,coeffTest,B.Z_ratio] using h

lemma real_mean (B : RealBox (Site n)) (hg : B.Grounded) (hA : ∀ i,B.activity i=A)
    (i : Site n) (V : ℝ) :
    (mean B.bare.law A V i 0).re =
      (V * (∫ x,Real.cos (x i) ∂B.law)) * (B.Z / B.bare.Z) := by
  have := B.bare.prob hg
  let F (x : Heights n) := Real.exp (weightPhase A 0 x) • front V i 0 x
  have hp (x : Heights n) : (F x).re = V * (Real.exp (B.phaseSum x) * Real.cos (x i)) := by
    have hc (y : ℝ) : (phase y).re = Real.cos y := by
      rw [phase,mul_comm,Complex.exp_ofReal_mul_I_re]
    simp only [F,front,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,hc,Pi.zero_apply,zero_add,phaseSum,
      weightPhase,hA,mul_sum]
    ring
  have hr : (∫x,(F x).re ∂B.bare.law) = (∫x,F x ∂B.bare.law).re :=
    integral_re (front_int A V i 0)
  change (∫ x,F x ∂B.bare.law).re = _
  rw [←hr]
  simp_rw [hp]
  rw [integral_const_mul,B.bare.eval,B.eval]
  have hw (x : Heights n) : B.bare.weight x * (Real.exp (B.phaseSum x)*Real.cos (x i))
      = B.weight x * Real.cos (x i) := by
    rw [←mul_assoc,bare_weight,←Real.exp_add,B.weight_exp]
  simp_rw [hw]
  have := (B.Z_pos hg).ne'
  field_simp

def uniform (d bK : ℝ) :=
  let q := (1+d)/2
  let C := Real.exp (bK/2) * Shell.baseCost d 1 (Shell.massiveMargin d)
  1 + ∑' k,env (total d q 4 C) (d/q) k

lemma uniform_pos {d : ℝ} (hd1 : d<1) (bK : ℝ) : 0<uniform d bK := by
  have ht := total_pos d 4 (show (1+d)/2<1 by linarith)
    (show 0<Real.exp (bK/2) * Shell.baseCost d 1 (Shell.massiveMargin d)
      by unfold Shell.baseCost; positivity)
  exact add_pos_of_pos_of_nonneg zero_lt_one
    (tsum_nonneg (fun k => by unfold env coeff; positivity))

theorem single_at (hd : 0<d) (hd1 : d<1) (bK : ℝ) (hN : 0<N)
    (ht : 0<t) (ht' : t ≤ (mesh N)^2) (p : Site n) :
    act d 1 bK (mesh N) *
      (∫ x,Real.cos (x p) ∂(box n d (4*act d 1 bK (mesh N)) t .N).law) ≤
      uniform d bK / (N:ℝ)^2 := by
  let q := (1+d)/2
  let C := Real.exp (bK/2) * Shell.baseCost d 1 (Shell.massiveMargin d)
  let V := amplitude d bK (mesh N)
  let A := 4*act d 1 bK (mesh N)
  let B := box N d A t .D
  have hq : 0<q := by unfold q; linarith
  have hC : 0<C := by unfold C Shell.baseCost; positivity
  have hA : 0≤A := by unfold A act amplitude mesh; positivity
  have hg : B.Grounded := grounded _ _ _ _ _ hd ht.le (Or.inl rfl)
  have hp := center_peak hN hd (show d<q by unfold q;linarith)
    (show q<1 by unfold q;linarith)
  have := B.bare.prob hg
  have hh := pay_bound hp bK hC (mass_majorant hN hd hq ht ht' A bK) 4 0
  rw [show act d 4 bK (mesh N) = A from by unfold A act; ring] at hh
  let i := middle hN
  have hu : (V * ∫x,Real.cos (x i) ∂B.law) * (B.Z / B.bare.Z) ≤ uniform d bK := by
    rw [←real_mean B hg (A:=A) (fun _=>rfl)]
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
      (hh.trans (le_add_of_nonneg_left zero_le_one)))
  have hv : V * (∫x,Real.cos (x i) ∂B.law) ≤ uniform d bK := by
    rcases le_total (V * ∫x,Real.cos (x i) ∂B.law) 0 with h|h
    · exact h.trans (uniform_pos hd1 bK).le
    exact (le_mul_of_one_le_right h (mass_lower B hg (fun _ => hA))).trans hu
  have hv0 : 0≤V := by unfold V amplitude mesh; positivity
  have hw := (mul_le_mul_of_nonneg_left (pad_single hN hd hA ht p) hv0).trans hv
  have hh' : act d 1 bK (mesh N) = ((N:ℝ)^2)⁻¹ * V := by rw [act,one_mul,mesh,inv_pow]; rfl
  change act d 1 bK (mesh N) * (∫x,Real.cos (x p) ∂(box n d A t .N).law) ≤ _
  rw [hh',mul_assoc,←div_eq_inv_mul]
  exact div_le_div_of_nonneg_right hw (sq_nonneg _)

theorem single {d : ℝ} (hd : 0<d) (hd1 : d<1) (bK : ℝ) :
    ∃ C:ℝ,0<C ∧ ∀ N n:ℕ,16≤N → N≤n → ∀ t:ℝ,0<t → t≤(mesh N)^2 →
    ∀ p : Site n, act d 1 bK (mesh N) *
      (∫ x,Real.cos (x p) ∂(box n d (4*act d 1 bK (mesh N)) t .N).law) ≤ C / (N:ℝ)^2 :=
  ⟨uniform d bK,uniform_pos hd1 bK,fun _ _ h _ _ ht ht' p =>
    single_at hd hd1 bK (by omega) ht ht' p⟩

end Debye.Mass
