import DBContactMass

/-! The weighted comparison between a connecting-cluster probability
and a signed two-point integral, in the actual joint law. -/
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace Debye.Cross.Cordon
open RealBox Grid

variable {ι : Type} [Fintype ι] {A : RealBox ι}
    {m N : ℕ} {b : Bool} {x y : Cell} {t c : ℝ} {B : RealBox (Site m)}

def kernel (A : RealBox ι) (i j : ι) := ∫ v, v i * v j ∂A.law

lemma kernel_eq (h : A.Grounded) (i j : ι) :
    (∫ ω, observable i j ω ∂A.absolute) = kernel A i j := by
  simpa only [kernel,mul_one] using A.observable_eval i j h
    (L:=fun _ => 1) measurable_const (by intro; norm_num)

lemma kernel_pos (h : A.Grounded) (i j : ι) : 0 ≤ kernel A i j := by
  rw [←kernel_eq h]
  exact integral_nonneg fun _ =>
    mul_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (hit_pos _ _)

lemma kernel_sum (h : A.Grounded) (I : Finset ι) :
    (∑ i ∈ I, ∑ j ∈ I, kernel A i j) =
      ∫ v, (∑ i ∈ I, v i)^2 ∂A.law := by
  have hi (i j : ι) : Integrable (fun x => x i * x j) A.law :=
    (A.coord_L2 h i).integrable_mul (A.coord_L2 h j)
  have he (v : ι → ℝ) : (∑ i ∈ I, v i)^2 = ∑ i ∈ I, ∑ j ∈ I, v i * v j := by
    rw [sq,sum_mul]
    exact sum_congr rfl fun _ _ => mul_sum _ _ _
  simp_rw [he]
  rw [integral_finsetSum I (fun i _ => integrable_finsetSum I (fun j _ => hi i j))]
  exact sum_congr rfl fun i _ => (integral_finsetSum I (fun j _ => hi i j)).symm

lemma account_int (h : A.Grounded) (I J : Finset ι) :
    Integrable (account I J) A.absolute :=
  integrable_finsetSum I fun i _ => integrable_finsetSum J fun j _ =>
    A.observable_int i j h

lemma account_eq (h : A.Grounded) (I J : Finset ι) :
    (∫ ω, account I J ω ∂A.absolute) = ∑ i ∈ I, ∑ j ∈ J, kernel A i j := by
  unfold account
  rw [integral_finsetSum I (fun i _ => integrable_finsetSum J
    (fun j _ => A.observable_int i j h))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum J (fun j _ => A.observable_int i j h)]
  exact sum_congr rfl fun j _ => kernel_eq h i j

def linked (m : ℕ) (b : Bool) (N : ℕ) (x y : Cell) :=
  {ω : Mark (Site m) | bridge b N x y ω.2}

lemma linked_meas : MeasurableSet (linked m b N x y) :=
  (Set.to_countable {S | bridge (m:=m) b N x y S}).measurableSet.preimage measurable_snd

lemma linked_rising : Rising (linked m b N x y) :=
  fun _ _ h hc => bridge.mono h.2 hc

lemma linked_le (h : B.Grounded) (he : B.bonds ⊆ Grid.bonds m) :
    B.probConnect (projectFlag b N x) (projectFlag b N y) ≤
    B.absolute.real (linked m b N x y) := by
  have := B.marked_prob h
  rw [←B.marked_connection _ _ h,absolute,measureReal_def,measureReal_def,
    Measure.map_apply radialMark_meas linked_meas]
  apply measureReal_mono (μ:=B.marked)
  intro ω hω
  have hs : ω.2 ⊆ Grid.bonds m := Subset.trans hω.1 he
  change connected (projectFlag b N x) (projectFlag b N y) (ω.2 ∩ Grid.bonds m)
  rw [inter_eq_left.mpr hs]
  exact hω.2

def LocalTest (B : RealBox (Site m)) (b : Bool) (N : ℕ) (x : Cell) (t c : ℝ) :=
  ∀ d, c ≤ B.absolute.real (success m b N x d t)

theorem pair_comparison (h : B.Grounded) (he : B.bonds ⊆ Grid.bonds m)
    (hN : 0 < N) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hx : LocalTest B b N x t c) (hy : LocalTest B b N y t c)
    (hf : ¬ localTo 4 x y) :
    t^2 * (c^4)^2 * B.probConnect (projectFlag b N x) (projectFlag b N y) ≤
    ∑ i ∈ patch m b N x, ∑ j ∈ patch m b N y, kernel B i j := by
  have := B.absolute_prob h
  apply le_trans (mul_le_mul_of_nonneg_left (linked_le h he) (by positivity))
  rw [←account_eq h]
  exact (B.absolute_assoc h).augment guard_meas guard_meas linked_meas
    guard_rising guard_rising linked_rising (by positivity) (by positivity)
    (guard_lower h hc hx) (guard_lower h hc hy) (account_int h _ _) (account_pos _ _)
    (fun _ hh => bridge.charge hh.1.1 hN ht hf hh.1.2 hh.2)

end Debye.Cross.Cordon
