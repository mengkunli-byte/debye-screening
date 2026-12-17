import Mathlib.MeasureTheory.Function.Floor
import DBPassage
import DBMarked
import DBTile
import DBColors

/-!
# Coarse calibration and the three explicit tests

The principal mean has range [-4T,4T), including the half-open boundary.
On the real field only long paths in cells with label zero are declared
bad. In the separate free comparison the field is first shifted to
label zero. These two events are intentionally different.
-/
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace Debye.Cross
open RealBox

def wind (T m : ℝ) := ⌊m/(8*T) + 1/2⌋
def principal (T m : ℝ) := m-8*T*(wind T m:ℝ)

lemma principal_bounds {T : ℝ} (h : 0 < T) (m : ℝ) :
    -(4*T) ≤ principal T m ∧ principal T m < 4*T := by
  have hm : (wind T m:ℝ)-1/2 ≤ m/(8*T) := by
    unfold wind
    linarith [Int.floor_le (m/(8*T)+1/2)]
  have hm' : m/(8*T) < (wind T m:ℝ)+1/2 := by
    unfold wind
    linarith [Int.lt_floor_add_one (m/(8*T)+1/2)]
  unfold principal
  constructor <;> linarith [(le_div_iff₀ (by positivity)).mp hm,(div_lt_iff₀ (by positivity)).mp hm']

lemma wind_shift {T : ℝ} (h : 0 < T) (m : ℝ) (k : ℤ) :
    wind T (m+8*T*k) = wind T m + k := by
  unfold wind
  rw [show (m+8*T*k)/(8*T)+1/2=m/(8*T)+1/2+k by field_simp; ring,
    Int.floor_add_intCast]

lemma principal_shift {T : ℝ} (h : 0 < T) (m : ℝ) (k : ℤ) :
    principal T (m+8*T*k) = principal T m := by
  unfold principal
  rw [wind_shift h]
  push_cast
  ring

lemma wind_small {T m : ℝ} (h : 0 < T) (hm : |m| ≤ T) : wind T m = 0 := by
  obtain ⟨h₁,h₂⟩ := principal_bounds h m
  obtain ⟨h₃,h₄⟩ := abs_le.mp hm
  unfold principal at *
  rcases lt_trichotomy (wind T m) 0 with ht|ht|ht
  · have ht' : (wind T m:ℝ) ≤ -1 := by exact_mod_cast (show wind T m ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_left ht' h.le]
  · exact ht
  have ht' : 1 ≤ (wind T m:ℝ) := by exact_mod_cast (show 1 ≤ wind T m by omega)
  linarith [mul_le_mul_of_nonneg_left ht' h.le]

def Offset (n : ℕ) (T : ℝ) (M : Cell → ℝ) (x : Cell) :=
  T < |principal T (M x)| ∨ ∃ y ∈ square n, Edge x y ∧ 2*T < |M x-M y|

variable {d R n L : ℕ} {T : ℝ} {o : Cell} {J : Cell → Finset (Grid.Site d)}

def label (J : Cell → Finset (Grid.Site d)) (L : ℕ) (T : ℝ)
    (ω : Mark (Grid.Site d)) (x : Cell) := wind T (avg J L ω.1 x)

def alarm (o : Cell) (R n : ℕ) (J : Cell → Finset (Grid.Site d)) (L : ℕ) (T : ℝ)
    (ω : Mark (Grid.Site d)) :=
  (square n).filter fun x => Offset n T (avg J L ω.1) x ∨
    (label J L T ω x = 0 ∧ LocalLong o R x ω.2)

lemma alarm_sub (ω : Mark (Grid.Site d)) : alarm o R n J L T ω ⊆ square n := filter_subset _ _

lemma alarm_cal (h : 0 < T) (ω : Mark (Grid.Site d)) :
    Calibrated n (alarm o R n J L T ω) T (avg J L ω.1) (label J L T ω) := by
  refine ⟨h,?_,?_⟩
  · intro x hx he
    by_contra! ht
    exact he (mem_filter.mpr ⟨(square_mem n x).mpr hx,Or.inl (Or.inl ht)⟩)
  · intro x y hx hy he hh
    by_contra! ht
    exact hh (mem_filter.mpr ⟨(square_mem n x).mpr hx,Or.inl
      (Or.inr ⟨y,(square_mem n y).mpr hy,he,ht⟩)⟩)

lemma alarm_trip (ω : Mark (Grid.Site d)) :
    Trigger o R n (alarm o R n J L T ω) (label J L T ω) ω.2 :=
  fun x hx hk hl => mem_filter.mpr ⟨(square_mem n x).mpr hx,Or.inr ⟨hk,hl⟩⟩

lemma average_meas (J : Cell → Finset (Grid.Site d)) (L : ℕ) (x : Cell) :
    Measurable (fun ω : Mark (Grid.Site d) => avg J L ω.1 x) :=
  (Finset.measurable_sum (J x) (fun i _ => (measurable_pi_apply i).comp measurable_fst)).div_const _

lemma wind_meas (T : ℝ) : Measurable (wind T) :=
  ((measurable_id.div_const (8*T)).add_const (1/2:ℝ)).floor

lemma principal_meas (T : ℝ) : Measurable (principal T) :=
  measurable_id.sub (((measurable_of_countable (fun i : ℤ => (i:ℝ))).comp (wind_meas T)).const_mul _)

lemma alarm_meas (hx : x ∈ square n) :
    MeasurableSet {ω : Mark (Grid.Site d) | x ∈ alarm o R n J L T ω} := by
  have he (ω : Mark (Grid.Site d)) : x ∈ alarm o R n J L T ω ↔ Offset n T (avg J L ω.1) x ∨
      (label J L T ω x = 0 ∧ LocalLong o R x ω.2) :=
    ⟨fun hv => (mem_filter.mp hv).2,fun hv => mem_filter.mpr ⟨hx,hv⟩⟩
  simp only [he,Offset,Set.ofPred_or, Set.ofPred_and]
  apply MeasurableSet.union
  · apply MeasurableSet.union
    · exact measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((principal_meas T).comp (average_meas J L x)))
    · simp only [Set.ofPred_exists,Set.ofPred_and]
      apply MeasurableSet.iUnion
      intro y
      by_cases hy : y ∈ square n ∧ Edge x y
      · simp only [hy.1,hy.2,Set.ofPred_true,Set.univ_inter]
        exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
          ((average_meas J L x).sub (average_meas J L y)))
      rcases not_and_or.mp hy with h|h <;> simp [h]
  · apply MeasurableSet.inter
    · exact measurableSet_eq_fun ((wind_meas T).comp (average_meas J L x)) measurable_const
    · exact (Set.to_countable {S : Finset (Grid.Site d × Grid.Site d) | LocalLong o R x S}).measurableSet.preimage measurable_snd

end Debye.Cross
