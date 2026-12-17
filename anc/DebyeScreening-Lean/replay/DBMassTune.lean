import DBMassNormalize
open Filter Real Topology
noncomputable section
namespace Debye.Mass
open Grid Cross

namespace Tune
variable {d:ℝ}
lemma z_bounds (hd:0<d) (ht:d<1) {r:ℕ} (hr:0<r) :
   1 < nextZ d r ∧ nextZ d r ≤ 4 := by
  have hp : (0:ℝ)<r := by positivity
  have h₁ : 1<((r+1:ℕ):ℝ)/(r:ℝ) := (one_lt_div hp).mpr (by exact_mod_cast Nat.lt_succ_self _)
  have h₂ : ((r+1:ℕ):ℝ)/(r:ℝ)≤2 := (div_le_iff₀ hp).mpr (by exact_mod_cast (show r+1≤2*r by omega))
  refine ⟨one_lt_rpow h₁ (by linarith), (Real.rpow_le_rpow_of_exponent_le h₁.le
    (show 2-d ≤ ((2:ℕ):ℝ) by norm_num;linarith)).trans ?_⟩
  rw [Real.rpow_natCast]; nlinarith

lemma z_slope (d:ℝ) : Tendsto (fun r:ℕ=>(r:ℝ)*(nextZ d r-1)) atTop (𝓝 (2-d)) := by
  have hu := (hasDerivAt_rpow_const (x:=1) (p:=2-d) (Or.inl one_ne_zero)).tendsto_slope_zero_right
  simp only [one_rpow,mul_one,smul_eq_mul] at hu
  have hv := hu.comp (tendsto_inv_atTop_nhdsGT_zero.comp
     (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply hv.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with r hr
  simp only [Function.comp_apply, inv_inv, nextZ]
  rw [show ((r+1:ℕ):ℝ)/r = 1+(r:ℝ)⁻¹ by push_cast; field_simp]

variable {ι : Type} {l:Filter ι} {s x q J:ι→ℝ} {A C K I b:ℝ}

lemma log_budget (hs:Tendsto s l atTop) (n:ℕ) :
    Tendsto (fun i => (log (s i))^n/s i) l (𝓝 0) := by
  simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero).comp hs

lemma extra_lim (hv:Tendsto x l atTop) : Tendsto (fun i=>extra (x i)) l (𝓝 0) := by
  have he : Tendsto (fun i=>exp (-(x i))) l (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp hv
  simpa [extra] using ((he.mul (((tendsto_const_nhds (x:=(1:ℝ))).sub he).inv₀
     (by norm_num))).const_mul (2:ℝ))

lemma normalized {j:ℝ} (hs:Tendsto s l atTop) (hq:Tendsto q l (𝓝 1))
   (hu:Tendsto J l (𝓝 j)) (hj:0<j) (hb:0<b) :
   Tendsto (fun i => net A C K (s i) (log (s i)) (q i)
       (rho A C K I b (s i) (log (s i)) (q i) (J i))) l (𝓝 0) := by
  have hx := Real.tendsto_log_atTop.comp hs
  have hix : Tendsto (fun i=>(log (s i))⁻¹) l (𝓝 0) := hx.inv_tendsto_atTop
  have his : Tendsto (fun i=>(s i)⁻¹) l (𝓝 0) := hs.inv_tendsto_atTop
  have htt : Tendsto (fun i=>base (s i) (log (s i))) l (𝓝 0) := by
    simpa [base,div_eq_mul_inv,pow_two,mul_assoc] using (log_budget hs 6).mul his
  have hex : Tendsto (fun i=>extra ((log (s i))^6*(q i)^2)) l (𝓝 0) :=
    extra_lim (((tendsto_pow_atTop (by norm_num : (6:ℕ) ≠ 0)).comp hx).atTop_mul_pos
      (by norm_num : 0<(1:ℝ)^2) (hq.pow 2))
  have hbill : Tendsto (fun i=>bill A C K (s i) (log (s i))) l (𝓝 (18*(4*A)/K^2+18*C)) := by
    simpa [bill] using (((((htt.const_mul 2).add_const (4*A)).const_mul 18).div_const
      (K^2)).add_const (18*C))
  have hfee : Tendsto (fun i=>fee A C K (s i) (log (s i)) (q i)) l
      (𝓝 ((18*(4*A)/K^2+18*C)/2)) := by
    simpa [fee] using (hex.mul (hix.pow 6)).add ((((hq.pow 2).mul hbill).add
      ((his.pow 2).const_mul (C*(π^2/2)))).div_const 2)
  have hrho : Tendsto (fun i=>rho A C K I b (s i) (log (s i)) (q i) (J i)) l
      (𝓝 (((18*(4*A)/K^2+18*C)/2)/(b*j))) := by
    simpa [rho,div_eq_mul_inv] using
       (hfee.mul ((hu.const_mul b).inv₀ (by positivity))).add ((hix.pow 6).const_mul (I/b))
  have h₁ := (((hq.pow 2).const_mul (18/K^2)).mul (log_budget hs 20)).mul his
  have h₂ := (hrho.const_mul (9/K^2)).mul (log_budget hs 20)
  have h₃ := (((((hix.pow 27).const_mul (A/9)).const_add 1).const_mul (9/K^2)).mul
    hrho).mul (log_budget hs 55)
  have h₄ := ((hq.pow 2).const_mul (72*A/K^2)).mul (hix.pow 3)
  have h₅ := ((hq.pow 2).const_mul (9*C)).mul (hix.pow 2)
  have h₆ := htt.const_mul (π^2*C/4)
  simpa [net] using (((((hex.add h₁).add h₂).add h₃).add h₄).add h₅).add h₆

end Tune

open Tune

theorem tune {d C A I ε:ℝ} {B:ℕ} (hd:0<d) (hd1:d<1) (_hC:0<C) (_hA:0<A)
    (_hI:0<I) (hε:0<ε) (hB:0<B) :
    ∀ᶠ r:ℕ in atTop, ∀ᶠ N:ℕ in atTop, feasible d C A I ε B r N := by
  let l := (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)
  let b := (48:ℝ)*B
  have hb : 0<b := by unfold b;positivity
  let s (u:ℕ×ℕ) := b*u.1
  let q (u:ℕ×ℕ) := 1+(s u*u.2)⁻¹
  let J (u:ℕ×ℕ) := (u.1:ℝ)*(nextZ d u.1-1)
  have hr : Tendsto (fun u : ℕ×ℕ => (u.1:ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_fst
  have hN : Tendsto (fun u : ℕ×ℕ => (u.2:ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_snd
  have hs : Tendsto s l atTop := hr.const_mul_atTop hb
  have hq : Tendsto q l (𝓝 1) := by
    simpa [q,mul_inv] using (hN.inv_tendsto_atTop.mul hs.inv_tendsto_atTop).const_add 1
  have hj : Tendsto J l (𝓝 (2-d)) := (z_slope d).comp tendsto_fst
  have hx : Tendsto (fun i => log (s i)) l atTop := tendsto_log_atTop.comp hs
  have h3 : Tendsto (fun i=>base (s i) (log (s i))) l (𝓝 0) := by
    simpa [base,div_eq_mul_inv,pow_two,mul_assoc] using (log_budget hs 6).mul hs.inv_tendsto_atTop
  have h4 : Tendsto (fun i=>A/9*(log (s i))⁻¹) l (𝓝 0) := by
    simpa using hx.inv_tendsto_atTop.const_mul (A/9)
  have he := normalized (A:=A) (C:=C) (K:=stiffness d) (I:=I) hs hq hj (by linarith) hb
  have res : ∀ᶠ u in l, feasible d C A I ε B u.1 u.2 := by
    filter_upwards [hx.eventually (eventually_ge_atTop 1),
      (log_budget hs 4).eventually_le_const zero_lt_one,
      h3.eventually_le_const zero_lt_one, h4.eventually_le_const (by norm_num : (0:ℝ)<1/2),
      he.eventually_le_const (by positivity : 0<ε^2/4),
      (eventually_gt_atTop (0:ℕ)).prod_mk (eventually_gt_atTop (0:ℕ))]
      with u h1 h2 h3' h4' he' hu
    obtain ⟨hy,hy'⟩ := z_bounds hd hd1 hu.1
    exact feasible_aux hB hu.1 hu.2 rfl (by unfold stiffness;positivity)
      (by unfold s b;push_cast;ring) rfl (show q u=1+(s u*u.2)⁻¹ from rfl)
      hy hy' h1 h2 h3' h4' he'
  exact res.curry

#print axioms tune

end Debye.Mass

