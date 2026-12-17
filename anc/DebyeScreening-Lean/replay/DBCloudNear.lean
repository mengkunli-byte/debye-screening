import DBCloudTile
open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ComplexConjugate Classical
noncomputable section
namespace Debye.Recovery.Cloud
variable {m M J k h T : ℕ} {U V : Plane} {α e : ℝ}
  {X : Type} [MeasurableSpace X] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [BorelSpace X] {μ : Measure X} [IsGaussian μ] {F : Plane → StrongDual ℝ X}

/-! One-square losses are bounded independently of the mesh k.
Use only the exponent α<2 from the two-dimensional shell estimate. -/
def excess (α e : ℝ) (k : ℕ) (x y : Plane) :=
  logKernel α e 1 x y + α * Real.log k

def baseFee (α e : ℝ) := 1+|16*envelopeConst α (|e|)|
def lowerFee (α e : ℝ) := 4*α+|e|
def localFee (α e : ℝ) :=
  Real.exp (2*lowerFee α e+baseFee α e)*baseFee α e

lemma base_pos (α e : ℝ) : 0 < baseFee α e := by unfold baseFee; positivity
lemma fee_pos (α e : ℝ) : 0 < localFee α e :=
  mul_pos (Real.exp_pos _) (base_pos ..)

lemma excess_lower (ha : 0≤α) (hk : 0<k) (a b : Square k) :
    -lowerFee α e ≤ excess α e k (place k U a) (place k U b) := by
  have hd : distH 1 (place k U a) (place k U b) ≤ 4*(k:ℝ) :=
    max_le (same_bound _ _) (by have h : (1:ℝ) ≤ k := Nat.one_le_cast.mpr hk;linarith)
  have h := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hd
  rw [Real.log_mul (by norm_num) (by positivity)] at h
  have h' := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  unfold lowerFee excess logKernel distH
  split <;> linarith [mul_le_mul_of_nonneg_left h ha,
    mul_le_mul_of_nonneg_left h' ha,neg_le_abs e,abs_nonneg e]

lemma upper_spike (ha : 0≤α) (hk : 0<k) (a b : Square k) :
    Real.exp (excess α e k (place k U a) (place k U b)) ≤
      spike α |e| k (distH 1 (place k U a) (place k U b)) := by
  have hd : distH 1 (place k U a) (place k U b) ≤ 4*(k:ℝ) :=
    max_le (same_bound _ _) (by have h : (1:ℝ) ≤ k := Nat.one_le_cast.mpr hk;linarith)
  have hp : 0 < distH 1 (place k U a) (place k U b) :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ht : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  rw [spike,ite_eq_left hd,peak, Real.rpow_def_of_pos (by positivity), ←Real.exp_add,Real.exp_le_exp]
  have hh := Real.log_le_log (div_pos ht hp)
    (show (k:ℝ)/distH 1 (place k U a) (place k U b) ≤
       1+2*k/distH 1 (place k U a) (place k U b) by
       rw [mul_div_assoc]; linarith [div_pos ht hp])
  rw [Real.log_div ht.ne' hp.ne'] at hh
  unfold excess logKernel
  split <;> linarith [mul_le_mul_of_nonneg_left hh ha,le_abs_self e,abs_nonneg e]

lemma spike_row (ha : 0≤α) (ht : α<2) (hk : 0<k) (a : Square k) :
    av k (fun b => Real.exp (excess α e k (place k U a) (place k U b))) ≤ baseFee α e := by
  have hs : SmallBall univ (uniformSquare k)
      (fun b => distH 1 (place k U a) (place k U b)) (16/((k:ℝ)*1)^2) := by
    simp_rw [distH, norm_sub_rev (place k U a)]
    exact ((grid_regular 1 k).spread zero_lt_one).shift U (place k U a)
  refine le_trans (av_le fun b=>upper_spike (e:=e) (U:=U) ha hk a b) ?_
  refine le_trans (spike_total (E:=|e|) (fun i _ => (uniform_weights hk).nonneg i)
    (fun i _ => lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (by positivity) hs (Nat.cast_pos.mpr hk) ha ht) ?_
  have he : envelopeConst α |e| *(16/((k:ℝ)*1)^2)*k^2 = 16*envelopeConst α |e| := by
    field_simp
  rw [he,baseFee]
  linarith [le_abs_self (16*envelopeConst α |e|)]

def bracket (α e : ℝ) (k : ℕ) (U V : Plane) (a b : Square k) :=
  av k fun c => av k fun d =>
    logKernel α e 1 (place k U a) (place k V b) -
    logKernel α e 1 (place k U a) (place k V d) -
    (logKernel α e 1 (place k U c) (place k V b) -
    logKernel α e 1 (place k U c) (place k V d))

lemma bracket_local (ha : 0≤α) (ht : α<2) (hk : 0<k) (a b : Square k) :
    bracket α e k U U a b ≤
     2*lowerFee α e+baseFee α e+excess α e k (place k U a) (place k U b) := by
  apply av_bound hk
  intro c
  let K (i j : Square k) := excess α e k (place k U i) (place k U j)
  refine le_trans (b:=av k (fun d=>2*lowerFee α e+K a b+Real.exp (K c d)))
    (av_le fun d=>?_) ?_
  · have h : -lowerFee α e ≤ K a d := excess_lower ha hk a d
    have h' : -lowerFee α e ≤ K c b := excess_lower ha hk c b
    have h'' := Real.add_one_le_exp (K c d)
    unfold K excess at *
    linarith
  rw [av_add, av_const hk]
  have h : av k (fun d=>Real.exp (K c d)) ≤ baseFee α e := spike_row ha ht hk c
  change _ ≤ 2*lowerFee α e+baseFee α e+K a b
  linarith

lemma local_sum (ha : 0≤α) (ht : α<2) (hk : 0<k) :
    av k (fun a => av k (fun b => Real.exp (bracket α e k U U a b))) ≤ localFee α e := by
  apply av_bound hk
  intro a
  refine le_trans (av_le fun b=>Real.exp_le_exp.mpr
    (bracket_local (e:=e) (U:=U) ha ht hk a b)) ?_
  simp_rw [Real.exp_add (2*lowerFee α e+baseFee α e)]
  rw [av_mul,localFee]
  exact mul_le_mul_of_nonneg_left (spike_row ha ht hk a) (Real.exp_pos _).le
end Debye.Recovery.Cloud
