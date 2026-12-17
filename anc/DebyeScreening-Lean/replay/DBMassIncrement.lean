import DBMassBulkCos

/-! Activity increments along a subsequence. The thermodynamic choice of
radius is made first; for each of those radii the mesh limit is ordinary. -/
noncomputable section
open MeasureTheory Filter Topology Finset
namespace Debye.Mass
open Grid Cross Press
variable {d : ℝ} {B r : ℕ}

lemma cheap_shell {f : ℕ → ℝ} {K : ℝ} (h : ∀ i : ℕ, 0 < i → f i ≤ K * (i:ℝ)^2) :
    ∃ C : ℝ, 0 < C ∧ ∃ᶠ i : ℕ in atTop, 0 < i ∧ f (i+1) - f i ≤ C*i := by
  let A := |K| + 1
  have ha : 0 < A := by unfold A; positivity
  refine ⟨3*A,by positivity,?_⟩
  by_contra hf
  rw [not_frequently] at hf
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hf.and (eventually_gt_atTop 0))
  have hill (i : ℕ) (hi : m ≤ i) :
      f m - A * (m:ℝ)^2 ≤ f i - A * (i:ℝ)^2 := by
    induction i,hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      obtain ⟨hg,hi'⟩ := hm i hi
      have h' := lt_of_not_ge (fun h => hg ⟨hi',h⟩)
      have hi'' : (1:ℝ) ≤ i := by exact_mod_cast hi'
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hi'' ha.le]
  obtain ⟨j,hj⟩ := exists_nat_gt (|f m - A * (m:ℝ)^2| + (m:ℝ) + 1)
  have hjm : m ≤ j := by
    exact_mod_cast (show (m:ℝ) ≤ j by linarith [abs_nonneg (f m - A * (m:ℝ)^2)])
  have hj1 : (1:ℝ) < j := by linarith [abs_nonneg (f m - A * (m:ℝ)^2), Nat.cast_nonneg (α:=ℝ) m]
  have hja := h j (hm _ hjm).2
  have hc : K + 1 ≤ A := add_le_add_left (le_abs_self K) 1
  nlinarith [hill _ hjm, neg_le_abs (f m - A * (m:ℝ)^2),Nat.cast_nonneg (α:=ℝ) m,
    mul_le_mul_of_nonneg_right hc (sq_nonneg (j:ℝ))]

def ray (A : Atlas d) (q : Square) (r : ℕ) :=
  (r:ℝ)^(2-d) * A.F .N q ((r:ℝ)^(2-d))

lemma unit_ray (A : Atlas d) (q : Square) (hr : 0 < r) :
    A.F .N (dilate q hr) 1 = ray A q r := by
  rw [A.scale_F hr (q:=q) rfl (by decide),one_mul]
  rfl

lemma next_ray (A : Atlas d) (q : Square) (hr : 0 < r) :
    A.F .N (dilate q hr) (nextZ d r) ≤ ray A q (r+1) := by
  have hr' : 0 < (r:ℝ) := by positivity
  have hk : 0 < ((r+1:ℕ):ℝ)^(2-d) := by positivity
  have he : nextZ d r * (r:ℝ)^(2-d) = ((r+1:ℕ):ℝ)^(2-d) := by
    rw [nextZ,Real.div_rpow (by positivity) hr'.le,div_mul_cancel₀ _ (by positivity)]
  rw [A.scale_F hr (q:=q) rfl (by decide),he,ray]
  apply mul_le_mul_of_nonneg_right
  · exact Real.rpow_le_rpow hr'.le (by exact_mod_cast Nat.le_succ r) (by linarith [A.hd1])
  · rw [Atlas.F,first_eq]
    exact ((A.ok _).positive A.hd A.hd1 hk _ _ (fun _ => Angular.Drive.win q) q .N).1

lemma frequent_shell (A : Atlas d) (q : Square) :
    ∃ C : ℝ, 0 < C ∧ ∃ᶠ r : ℕ in atTop, ∃ hr : 0 < r,
    A.F .N (dilate q hr) (nextZ d r) - A.F .N (dilate q hr) 1 ≤ C*r := by
  obtain ⟨K,hK⟩ := A.area_bound q (z:=1) one_pos
  obtain ⟨C,hC,hf⟩ := cheap_shell (f:=ray A q) (K:=K) (fun r hr => by
    rw [← unit_ray A q hr]
    exact hK rfl)
  refine ⟨C,hC,hf.mono fun r hr => ⟨hr.1,?_⟩⟩
  rw [unit_ray]
  exact (sub_le_sub (next_ray A q hr.1) (le_refl _)).trans hr.2

lemma side_eq (hB : 0 < B) (hr : 0 < r) (N : ℕ) :
    order (dilate (⟨0,24*B,by positivity⟩ : Square) hr) N = side (B*r*N) := by
  have he : ((dilate (⟨0,24*B,by positivity⟩ : Square) hr).radius) * N =
      ((24 * (B*r*N):ℕ):ℝ) := by
    simp only [dilate]
    push_cast
    ring
  rw [order,he,Nat.floor_natCast,Cross.side]
  ring

theorem increment (hd : 0 < d) (hd1 : d < 1) : SmallIncrement d (renorm d) := by
  obtain ⟨ν,Z,h⟩ := finite_exists hd hd1 1
  obtain ⟨A⟩ := atlas_of h hd hd1
  intro B hB
  let q : Square := ⟨0,24*B,by positivity⟩
  obtain ⟨C,hC,hf⟩ := frequent_shell A q
  refine ⟨C+1,by positivity,hf.mono ?_⟩
  rintro r ⟨hr,ht⟩
  have hq := (total_limit A (nextZ d r) (dilate q hr)).sub (total_limit A 1 (dilate q hr))
  have he : A.F .N (dilate q hr) (nextZ d r) - A.F .N (dilate q hr) 1 < (C+1)*r := by
    linarith [show 0 < (r:ℝ) by positivity]
  filter_upwards [hq.eventually (gt_mem_nhds he)] with N hn
  change bulkTotal d _ (order (dilate q hr) N) N - bulkTotal d _ (order (dilate q hr) N) N < _ at hn
  unfold q at hn
  rw [side_eq hB hr N,total_eq hd _ (centerPin _),total_eq hd 1 (centerPin _)] at hn
  simpa only [one_mul] using hn.le

#print axioms increment
end Debye.Mass
