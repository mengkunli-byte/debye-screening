import DBMassTheta
import DBFreeStrip
import DBWindPins
import DBWarm
import DBRatioPatch

/-! Periodic disintegration of the Neumann lattice lift. -/
open MeasureTheory Real Finset Filter
open scoped Topology
noncomputable section
namespace Debye.Mass
open Grid Cross RealBox

variable {n : ℕ} {d a t : ℝ}

def step (k : ℤ) : Heights n := fun _ => 2*π*k

def invariant (F : Heights n → ℝ) := ∀ x k,F (x+step k) = F x

def principalX (x : Heights n) := principalLift univ (π/4) x

def W (x : Heights n) := ∑ i, x i ^ 2

def V (x : Heights n) := W (centered x)

def funding (t : ℝ) (x : Heights n) := exp (-t/2 * V x) * theta (t*n^2) (averageH x)

lemma W_center (x : Heights n) [NeZero n] :
    W x = V x + (n:ℝ)^2 * averageH x ^ 2 := by
  have h : ∑ i, x i = (n:ℝ)^2 * averageH x := by
    rw [averageH, show (Fintype.card (Site n):ℝ) = n^2 by simp [Site, sq]]
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    field_simp
  have e : V x = ∑ i,(x i^2 - 2*averageH x*x i + averageH x^2) :=
    sum_congr rfl fun i _ => by unfold Grid.centered;ring
  rw [e,sum_add_distrib,sum_sub_distrib,← mul_sum,h,sum_const,card_univ,nsmul_eq_mul,
    show (Fintype.card (Site n):ℝ) = n^2 by simp [Site,sq],W]
  ring

lemma mean_step [NeZero n] (x : Heights n) (k : ℤ) :
    averageH (x+step k) = averageH x + 2*π*k := by
  simpa only [sub_neg_eq_add] using! averageH_sub x (-(2*π*k))

lemma V_step [NeZero n] : invariant (V (n:=n)) := by
  intro x k
  unfold V
  congr 1
  simpa only [sub_neg_eq_add] using! centered_sub x (-(2*π*k))

lemma center_lift (x : Heights n) :
    principalX x = x+step (-wind (π/4) (averageH x)) := by
  funext i
  simp only [principalX,principalLift,Pi.add_apply,mean,card_univ,step,Int.cast_neg,averageH]
  ring

lemma W_principal [NeZero n] (x : Heights n) :
    W (principalX x) = V x + (n:ℝ)^2 * Cross.principal (π/4) (averageH x)^2 := by
  rw [W_center,center_lift,V_step x,mean_step,Int.cast_neg,Cross.principal]
  ring

lemma periodic_principal [NeZero n] (x : Heights n) (k : ℤ) :
    principalX (x+step k) = principalX x := by
  rw [center_lift,center_lift,mean_step,
    show 2*π*(k:ℝ) = 8*(π/4)*k by ring,wind_shift (by positivity)]
  funext i
  simp only [Pi.add_apply,step,Int.cast_neg,Int.cast_add]
  ring

lemma funding_invariant [NeZero n] (t : ℝ) : invariant (funding (n:=n) t) := by
  intro x k
  rw [funding,funding,V_step x,mean_step,
    show 2*π*(k:ℝ) = 8*(π/4)*k by ring,←theta_shift (t*n^2) (_+_),
    principal_shift (by positivity),theta_shift]

lemma funding_meas (t : ℝ) : Measurable (funding (n:=n) t) := by
  unfold funding V W Grid.centered theta pulse averageH
  fun_prop

lemma funding_nn (t : ℝ) (x : Heights n) : 0 ≤ funding t x :=
  mul_nonneg (exp_pos _).le (theta_nn _ _)

lemma funding_le [NeZero n] (ht : 0 < t) (x : Heights n) :
    funding t x ≤ theta (t*n^2) (averageH x) :=
  mul_le_of_le_one_left (theta_nn _ _) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)))

lemma weight_step [NeZero n] (d a t : ℝ) (x : Heights n) (k : ℤ) :
    (box n d a t .N).weight (x + step k) =
     (box n d a 0 .N).weight x * exp (-t/2 * V x) * pulse (t*n^2) (averageH x) k := by
  have hq : (box n d a t .N).q (x + step k) =
      t*W (x+step k) + (box n d a 0 .N).q x := by
    simp [Grid.box,q,step,W,mul_sum]
  have hp : (box n d a t .N).phaseSum (x + step k) =
      (box n d a 0 .N).phaseSum x := by
    simp [Grid.box,phaseSum,step,mul_comm (2*π) _,Real.cos_add_int_mul_two_pi]
  rw [weight,hq,hp,W_center,V_step x,mean_step,weight,pulse,← exp_add,← exp_add]
  congr 1
  ring

lemma fold (p : Site n) {g G : Heights n → ℝ} (hi : Integrable g) (hn : ∀ v,0 ≤ g v)
    (hs : ∀ v, HasSum (fun k => g (v+step k)) (G v)) :
    (∫ v in strip p,G v) = ∫ v,g v := by
  have hp : MeasurableSet (strip p) := (measurable_pi_apply p) measurableSet_Ioc
  let T (k : ℤ) := {v : Heights n | v - step k ∈ strip p}
  have H (v : Heights n) : ∃! k, v ∈ T k := by
    change ∃! a : ℤ, v p - 2*π*(a:ℝ) ∈ Set.Ioc 0 (2*π)
    simpa only [zsmul_eq_mul, zero_add, mul_comm _ (2*π)] using
      existsUnique_sub_zsmul_mem_Ioc Real.two_pi_pos (v p) 0
  have hm k : MeasurableSet (T k) := (measurable_id.sub_const (step k)) hp
  have hd : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun v h1 h2 => hij ((H v).unique h1 h2)
  have hU : (⋃ i,T i) = Set.univ :=
    Set.eq_univ_of_forall fun v => Set.mem_iUnion.mpr (H v).exists
  have he k : (∫ v in strip p,g (v+step k)) = ∫ v in T k,g v := by
    rw [← integral_indicator hp,← integral_indicator (hm k),
      ← integral_add_right_eq_self ((T k).indicator g) (step k)]
    congr 1
    ext v
    by_cases hv : v ∈ strip p <;> simp [Set.indicator,T,hv]
  apply Pins.Winding.series_integral (F:=fun k v => g (v+step k)) (fun _ _ => hn _)
    (fun k => ((measurePreserving_add_right volume (step k)).integrable_comp_of_integrable hi).integrableOn) hs
  simp_rw [he]
  have hh := hasSum_integral_iUnion hm hd (hi.integrableOn (s:=⋃ i,T i))
  rwa [hU,setIntegral_univ] at hh

end Debye.Mass
