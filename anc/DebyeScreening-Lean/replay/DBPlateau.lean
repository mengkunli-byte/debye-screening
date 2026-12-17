import DBLocalTail

/-!
# Exponential estimate for paths, after the three coarse tests (§7.1)

The period is 8T (so in the manuscript T = π/4). No a priori bound on
the integer labels, and no comparison of real fields near a wall, enter
this argument. The hypothesis on a *single* volume is joint sparsity
of the tests and a variance budget on the sum of the detector values.
-/
noncomputable section
open Finset MeasureTheory
namespace Debye.Cross

def flag (B : Finset Cell) (k : Cell → ℤ) (x : Cell) : ℝ :=
  if x ∈ B ∨ k x ≠ 0 then 1 else 0

structure Calibrated (n : ℕ) (B : Finset Cell) (T : ℝ)
    (m : Cell → ℝ) (k : Cell → ℤ) : Prop where
  pos : 0 < T
  close : ∀ x, InBox n x → x ∉ B → |m x - 8*T*(k x:ℝ)| ≤ T
  step : ∀ x y, InBox n x → InBox n y → Edge x y → x ∉ B → |m x-m y| ≤ 2*T

variable {n : ℕ} {b : Finset Cell} {T : ℝ} {m : Cell → ℝ} {k : Cell → ℤ}

lemma Calibrated.equal (h : Calibrated n b T m k)
    {x y : Cell} (hx : InBox n x) (hy : InBox n y) (he : Edge x y)
    (hx' : x ∉ b) (hy' : y ∉ b) : k x = k y := by
  have ha := abs_le.mp (h.close x hx hx')
  have hb := abs_le.mp (h.close y hy hy')
  have hc := abs_le.mp (h.step x y hx hy he hx')
  rcases lt_trichotomy (k x) (k y) with hh|hh|hh
  · have hz : (k x:ℝ)+1 ≤ k y := by exact_mod_cast (show k x + 1 ≤ k y by omega)
    linarith [h.pos,mul_le_mul_of_nonneg_left hz h.pos.le]
  · exact hh
  · have hz : (k y:ℝ)+1 ≤ k x := by exact_mod_cast (show k y + 1 ≤ k x by omega)
    linarith [h.pos,mul_le_mul_of_nonneg_left hz h.pos.le]

lemma Calibrated.stable (h : Calibrated n b T m k) : Stable n b (flag b k) := by
  intro u v hu hv he hu' hv'
  simp [flag,h.equal hu hv he hu' hv',hu',hv']

lemma Calibrated.wrong (h : Calibrated n b T m k)
    {x : Cell} (hx : InBox n x) (hx' : x ∉ b) (hz : k x ≠ 0) :
    4*T ≤ |m x| := by
  have ha := abs_le.mp (h.close x hx hx')
  rcases lt_or_gt_of_ne hz with he|he
  · have hh : (k x:ℝ) ≤ -1 := by exact_mod_cast (show k x ≤ -1 by omega)
    linarith [h.pos,mul_le_mul_of_nonneg_left hh h.pos.le, neg_le_abs (m x)]
  · have hh : 1 ≤ (k x:ℝ) := by exact_mod_cast (show 1 ≤ k x by omega)
    linarith [h.pos,mul_le_mul_of_nonneg_left hh h.pos.le, le_abs_self (m x)]

def total (n : ℕ) (g : ℝ → ℝ) (m : Cell → ℝ) := ∑ x ∈ square n, g (m x)
def mass (n : ℕ) : ℝ := (square n).card

lemma mass_pos (n : ℕ) : 0 < mass n := by
  rw [mass,square_card]
  positivity

lemma Calibrated.outside (h : Calibrated n b T m k) (hn : 0 < n)
    (ha : ¬areaFail n b) {g : ℝ → ℝ} (hg : ∀ r, 0 ≤ g r)
    (hg' : ∀ r, 4*T ≤ |r| → 1 ≤ g r) (ht : total n g m < mass n / 2) :
    ∃ u, InBox n u ∧ flag b k u = 0 ∧ ∀ C ∈ components b, u ∉ hull C := by
  let H := (components b).biUnion hull
  let S := square n \ H
  have hs : S ⊆ square n := sdiff_subset
  have hsize : mass n / 2 ≤ (S.card:ℝ) := by
    have hh : (square n).card ≤ S.card + H.card := card_le_card_sdiff_add_card
    have hm : 4 * H.card < (square n).card := by rw [square_card]; exact (area_good hn ha).2
    have he : (square n).card ≤ 2 * S.card := by omega
    exact (div_le_iff₀ (by norm_num)).mpr
      (by rw [mul_comm,mass]; exact_mod_cast he)
  by_contra! hz
  have hh (x) (hx : x ∈ S) : 1 ≤ g (m x) := by
    have hu := (square_mem n x).mp (hs hx)
    have hout : ∀ C ∈ components b, x ∉ hull C := fun C hc hC =>
      (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨C,hc,hC⟩)
    have hnb : x ∉ b := fun hb => hout (component b x) (mem_image_of_mem _ hb) (mem_hull (rooted hb))
    have hw : k x ≠ 0 := by
      intro he
      obtain ⟨C,hc,hC⟩ := hz x hu (by simp [flag,hnb,he])
      exact hout C hc hC
    exact hg' _ (h.wrong hu hnb hw)
  apply (not_le.mpr ht)
  calc
    _ ≤ (S.card:ℝ) := hsize
    _ = ∑ _x ∈ S, (1:ℝ) := by simp
    _ ≤ ∑ x ∈ S, g (m x) := sum_le_sum hh
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => hg _

/-- A path visiting only sites where the bad test has fired or the
nearest integer is nonzero. The steps record stays as well as edges. -/
def Passage (n : ℕ) (b : Finset Cell) (k : Cell → ℤ) (x : Cell) (D : ℝ) : Prop :=
  ∃ w : ℕ → Cell, ∃ l : ℕ, w 0 = x ∧ D ≤ dist x (w l) ∧
    (∀ i < l, w i = w (i+1) ∨ Edge (w i) (w (i+1))) ∧
    (∀ i ≤ l, InBox n (w i)) ∧ (∀ i ≤ l, flag b k (w i) = 1)

lemma Calibrated.localize (h : Calibrated n b T m k) (hn : 0 < n)
    (ha : ¬areaFail n b) {g : ℝ → ℝ} (hg : ∀ r, 0 ≤ g r)
    (hg' : ∀ r, 4*T ≤ |r| → 1 ≤ g r) (ht : total n g m < mass n / 2)
    {x : Cell} {D : ℝ} (hp : Passage n b k x D) : localEvent x D b := by
  obtain ⟨w,l,he,hd,hw,hw',hf⟩ := hp
  obtain ⟨C,hc,hh⟩ := h.stable.confined (area_good hn ha).1 (h.outside hn ha hg hg' ht) hw hw' hf
  have hx : x ∈ hull C := he ▸ hh 0 (Nat.zero_le _)
  exact ⟨C,hc,hx,hd.trans ((comp_connected hc).hull_dist hx (hh l le_rfl))⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

lemma cheby {X : Ω → ℝ} {u m V : ℝ}
    (hu : 0 < u) (hm : m ≤ u/4)
    (hs : MeasurableSet {ω | u/2 ≤ X ω})
    (hi : Integrable (fun ω => (X ω-m)^2) μ)
    (hv : (∫ ω, (X ω-m)^2 ∂μ) ≤ V*u) :
    μ.real {ω | u/2 ≤ X ω} ≤ 16*V/u := by
  let A := {ω | u/2 ≤ X ω}
  have hp : (u/4)^2 * μ.real A ≤ V*u := by
    calc
      _ = ∫ ω, (u/4)^2*hit A ω ∂μ := by rw [integral_const_mul,hit_prob hs]
      _ ≤ ∫ ω, (X ω-m)^2 ∂μ := by
        apply integral_mono ((hit_int hs).const_mul _) hi
        intro ω
        change (u/4)^2 * hit A ω ≤ (X ω-m)^2
        by_cases h : ω ∈ A
        · rw [hit_mem h,mul_one]
          change u/2 ≤ X ω at h
          exact pow_le_pow_left₀ (by positivity) (by linarith) _
        · rw [hit_out h,mul_zero]
          exact sq_nonneg _
      _ ≤ _ := hv
  apply (le_div_iff₀ hu).mpr
  apply (mul_le_mul_iff_left₀ hu).mp
  change (μ.real A*u)*u ≤ _
  linarith

/-- Uniform in the vessel side n. Only the last two terms disappear on
exhaustion. The distance D here is measured in coarse mesh units. -/
theorem no_plateau {p V m₀ : ℝ} {B : Ω → Finset Cell}
    {M : Ω → Cell → ℝ} {K : Ω → Cell → ℤ}
    (h : Sparse μ B p) (hr : Rate p) (hn : 0 < n)
    (hE : ∀ ω, B ω ⊆ square n) (hc : ∀ ω, Calibrated n (B ω) T (M ω) (K ω))
    {g : ℝ → ℝ} (hg : ∀ r, 0 ≤ g r) (hg' : ∀ r, 4*T ≤ |r| → 1 ≤ g r)
    (hm : m₀ ≤ mass n / 4)
    (hs : MeasurableSet {ω | mass n / 2 ≤ total n g (M ω)})
    (hi : Integrable (fun ω => (total n g (M ω)-m₀)^2) μ)
    (hv : (∫ ω, (total n g (M ω)-m₀)^2 ∂μ) ≤ V*mass n)
    {A : Set Ω} {x : Cell} {D : ℝ} (ha : ∀ ω ∈ A, Passage n (B ω) (K ω) x D) :
    μ.real A ≤ Real.exp (-D) + Real.exp (-(n:ℝ)/8) + 16*V/mass n := by
  let U := {ω | localEvent x D (B ω)}
  let W := {ω | areaFail n (B ω)}
  let Z := {ω | mass n / 2 ≤ total n g (M ω)}
  have hsub : A ⊆ U ∪ W ∪ Z := by
    intro ω hω
    by_cases hw : ω ∈ W
    · exact Or.inl (Or.inr hw)
    by_cases hz : ω ∈ Z
    · exact Or.inr hz
    exact Or.inl (Or.inl ((hc ω).localize hn hw hg hg' (lt_of_not_ge hz) (ha ω hω)))
  apply (measureReal_mono hsub (measure_ne_top μ _)).trans
  apply (measureReal_union_le _ _).trans
  refine add_le_add ((measureReal_union_le _ _).trans
    (add_le_add (h.local_bound hr hE x D) (h.area hr hn hE))) ?_
  exact cheby (X:=fun ω => total n g (M ω)) (mass_pos n) hm hs hi hv

end Debye.Cross
