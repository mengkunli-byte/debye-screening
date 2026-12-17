import DBMassCos
/-! Inserting a profile of cosine charges into the two massive laws. -/
open MeasureTheory Real Finset
noncomputable section
namespace Debye.Mass
open RealBox Grid
variable {n : ℕ} {d s t a b D : ℝ} {u v w : Heights n}

def spot (μ : Measure (Heights n)) (a : ℝ) (i : Site n) :=
  ∫ x,a * cos (x i) ∂μ

lemma spot_nonneg (hd : 0 < d) (ht : 0 < t) (ha : 0 ≤ a) (hu : 0 ≤ u) (i : Site n) :
    0 ≤ spot (tuned d t u).law a i := by
  have h := cos_nonneg hd ht hu (Pi.single i 1)
  simp_rw [one_field] at h
  rw [spot,integral_const_mul]
  exact mul_nonneg ha h

lemma spot_order (hd : 0 < d) (hs : 0 < s) (hst : s ≤ t) (ha : 0 ≤ a)
    (hu : 0 ≤ u) (hv : u ≤ v) (i : Site n) :
    spot (tuned d s u).law a i ≤ spot (tuned d t v).law a i := by
  have h := cos_order hd hs hst hu hv (Pi.single i 1)
  simp_rw [one_field] at h
  rw [spot,spot,integral_const_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left h ha

def Stamp (n : ℕ) (d a t D : ℝ) : Prop :=
  ∀ i : Site n, a * (∫ x, cos (x i) ∂(box n d (4*a) t .N).law) ≤ D

lemma Stamp.cap (hd : 0 < d) (hs : 0 < s) (hst : s ≤ t) (ha : 0 ≤ a)
    (hu : 0 ≤ u) (hv : ∀ i,u i ≤ 4*a) (h : Stamp n d a t D) (i : Site n) :
    spot (tuned d s u).law a i ≤ D := by
  refine (spot_order hd hs hst ha hu (v:=fun _ => 4*a) hv i).trans ?_
  rw [spot,tuned_const,integral_const_mul]
  exact h i

def meter (a : ℝ) (w : Heights n) := tuned 0 0 (a • w)
def profile (a : ℝ) (w : Heights n) (b : ℝ) (i : Site n) := a + b * (a * w i)
def depth (μ : Measure (Heights n)) (a : ℝ) (w : Heights n) (b : ℝ) :=
  ∫ x, exp (b * (meter a w).phaseSum x) ∂μ
def note (μ : Measure (Heights n)) (a : ℝ) (w : Heights n) (b : ℝ) (i : Site n) :=
  ∫ x, a * cos (x i) * exp (b * (meter a w).phaseSum x) ∂μ
def tag (μ : Measure (Heights n)) (a : ℝ) (w : Heights n) (i : Site n) :=
  ∫ x, a * cos (x i) * (meter a w).phaseSum x ∂μ
def tab (μ : Measure (Heights n)) (a : ℝ) (w : Heights n) :=
  ∫ x, (meter a w).phaseSum x ∂μ

lemma meter_meas (a : ℝ) (w : Heights n) : Measurable (meter a w).phaseSum := by
  exact (show Continuous (meter a w).phaseSum by unfold phaseSum;fun_prop).measurable

lemma tuned_weight (d t a b : ℝ) (w x : Heights n) :
    (tuned d t (profile a w b)).weight x =
      (box n d a t .N).weight x * exp (b * (meter a w).phaseSum x) := by
  rw [weight,weight,←exp_add]
  congr 1
  have eq : (tuned d t (profile a w b)).q x = (box n d a t .N).q x := rfl
  rw [eq,sub_add_eq_add_sub]
  congr 1
  simp only [phaseSum,tuned,profile,box,meter,Pi.smul_apply,smul_eq_mul,mul_sum,
    ←sum_add_distrib]
  exact sum_congr rfl (fun i _ => by ring)

lemma depth_eq (d t a b : ℝ) (w : Heights n) :
    depth (box n d a t .N).law a w b =
    (tuned d t (profile a w b)).Z / (box n d a t .N).Z := by
  rw [depth,eval]
  simp_rw [←tuned_weight]
  rfl

lemma depth_pos (hd : 0 < d) (ht : 0 < t) (a b : ℝ) (w : Heights n) :
    0 < depth (box n d a t .N).law a w b := by
  rw [depth_eq]
  exact div_pos (Z_pos _ (tuned_ground hd ht _)) (Z_pos _ (tuned_ground hd ht (fun _ => a)))

lemma note_eq (hd : 0 < d) (ht : 0 < t) (a b : ℝ) (w : Heights n) (i : Site n) :
    note (box n d a t .N).law a w b i =
      depth (box n d a t .N).law a w b * spot (tuned d t (profile a w b)).law a i := by
  rw [note,depth_eq,spot,eval,eval]
  have he (x : Heights n) : (box n d a t .N).weight x *
      (a * cos (x i) * exp (b * (meter a w).phaseSum x)) =
      (tuned d t (profile a w b)).weight x * (a * cos (x i)) := by
    rw [tuned_weight];ring
  simp_rw [he]
  have hp := (tuned d t (profile a w b)).Z_pos (tuned_ground hd ht _)
  have hq := (box n d a t .N).Z_pos (tuned_ground hd ht (fun _ => a))
  field_simp
  exact integral_congr_ae (ae_of_all _ (fun x => by dsimp;ring))

lemma profile_cap (ha : 0 ≤ a) (hw : 0 ≤ w) (hw' : ∀ i, w i ≤ 1)
    (hb : |b| ≤ 1) : 0 ≤ profile a w b ∧ ∀ i,profile a w b i ≤ 4*a := by
  have hh (i : Site n) : |b * (a*w i)| ≤ a := by
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (show 0 ≤ w i from hw i)]
    exact (mul_le_of_le_one_left (mul_nonneg ha (hw i)) hb).trans
      (mul_le_of_le_one_right ha (hw' i))
  refine ⟨fun i => ?_,fun i => ?_⟩
  · change 0 ≤ a + b*(a*w i)
    linarith [(abs_le.mp (hh i)).1]
  · unfold profile
    linarith [(abs_le.mp (hh i)).2]

end Debye.Mass
