import DBPinPrefix

/-! The positive-mass comparison charges only a window, not the whole
macroscopic warm box. No kernel estimate on distant, unused sites is
needed. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Pins
open Grid Slits RealBox

variable {n N R r : ℕ} {K : ℝ} {B : RealBox (Site n)}
    {c p : Site n} {S H : Finset (Site n)}

lemma window_card (c : Site n) (r : ℕ) : (region c r).card ≤ (2*r+1)^2 := by
  let f : Site n → ℕ × ℕ := fun i => (i.1.val+r-c.1.val,i.2.val+r-c.2.val)
  have h (i : Site n) (hi : i ∈ region c r) :
      f i ∈ range (2*r+1) ×ˢ range (2*r+1) := by
    rw [in_region,range_le] at hi
    simp only [f,mem_product,mem_range]
    omega
  have hf : Set.InjOn f (region c r : Set (Site n)) := by
    intro i hi j hj he
    have ht := range_le.mp (in_region.mp hi)
    have hu := range_le.mp (in_region.mp hj)
    simp only [f,Prod.mk.injEq] at he
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  simpa only [card_product,card_range,sq] using card_le_card_of_injOn f h hf

lemma local_card (p : Site n) (hN : 0 < N) :
    (region p (4*N)).card ≤ 81*N^2 := by
  refine (window_card _ _).trans ?_
  simpa only [mul_pow,show 9^2=(81:ℕ) by decide] using
    Nat.pow_le_pow_left (show 2*(4*N)+1≤9*N by omega) 2

lemma large_card (c : Site n) (hN : 0 < N) (hR : 0 < R) :
    (region c (13*R*N)).card ≤ 729*R^2*N^2 := by
  refine (window_card _ _).trans ?_
  have hp : 0<R*N := by positivity
  simpa only [mul_pow,show 27^2=(729:ℕ) by decide] using
    Nat.pow_le_pow_left (show 2*(13*R*N)+1 ≤ 27*R*N by rw [mul_assoc 13,mul_assoc 27];omega) 2

lemma in_large (_hN : 0 < N) (hR : 10000≤R) (hp : rangeOf c p≤12*R*N) :
    region p (4*N) ⊆ region c (13*R*N) := by
  intro i hi
  have hu := range_le.mp (in_region.mp hi)
  have hs := range_le.mp hp
  have ht := Nat.mul_le_mul_right N hR
  rw [mul_assoc] at hs
  rw [in_region,range_le,mul_assoc]
  omega

def masked (B : RealBox (Site n)) (hB : B.Grounded) (S : Finset (Site n)) (N : ℕ) :
    History (Site n) := ⟨B,hB,fun i => if i∈S then ((N:ℝ)⁻¹)^2 else 0,by
      intro i;split <;> positivity⟩

lemma masked_tally (hB : B.Grounded) (a b : Site n → ℝ)
    (ha : ∀ i∉S,a i=0) (hb : ∀ i∉S,b i=0) :
    tally a b (masked B hB S N).kernel =
      tally a b (current B hB (((N:ℝ)⁻¹)^2) (sq_nonneg _)).kernel := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : i∈S
  · by_cases hj : j∈S
    · simp only [History.kernel,masked,current,hi,hj,ite_true]
    simp [hb j hj]
  simp [ha i hi]

def Upper (B : RealBox (Site n)) (c : Site n) (N R : ℕ) (K : ℝ) : Prop :=
  ∀ S ⊆ region c (13*R*N), (∫ x,(∑ i∈S,x i)^2 ∂B.law) ≤ K*(N:ℝ)^2*S.card

theorem Upper.cap (h : Upper B c N R K) (hK : 0≤K) (hN : 0<N) (hR : 0<R)
    (hg : B.Grounded) :
    (masked B hg (region c (13*R*N)) N).meanSquare ≤ 729*K*(R:ℝ)^2 := by
  let S := region c (13*R*N)
  have he (x : Heights n) :
      (fieldSum (masked B hg S N).scale x)^2 = ((N:ℝ)⁻¹)^4 * (∑ i∈S,x i)^2 := by
    simp only [fieldSum,masked,ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter,←mul_sum]
    ring
  change (∫ x,(fieldSum (masked B hg S N).scale x)^2 ∂B.law) ≤ _
  simp_rw [he]
  rw [integral_const_mul]
  have ht : (S.card:ℝ) ≤ 729*(R:ℝ)^2*(N:ℝ)^2 := by exact_mod_cast large_card c hN hR
  refine (mul_le_mul_of_nonneg_left ((h S (Subset.refl _)).trans
    (mul_le_mul_of_nonneg_left ht (by positivity))) (by positivity : 0≤((N:ℝ)⁻¹)^4)).trans_eq ?_
  field_simp

lemma Upper.local_cost (h : Upper B c N R K) (hK : 0≤K) (hN : 0<N) (hR : 10000≤R)
    (hp : rangeOf c p ≤ 12*R*N) :
    (∫ x,(∑ i∈region p (4*N),x i)^2 ∂B.law) ≤ 81*K*(N:ℝ)^4 := by
  have ht : ((region p (4*N)).card:ℝ) ≤ 81*(N:ℝ)^2 := by exact_mod_cast local_card p hN
  exact (h _ (in_large hN hR hp)).trans ((mul_le_mul_of_nonneg_left ht
    (by positivity : 0≤K*(N:ℝ)^2)).trans_eq (by ring))

lemma Upper.local_pin (h : Upper B c N R K) (hK : 0≤K) (hN : 0<N) (hR : 10000≤R)
    (hg : B.Grounded) (ha : ∀ i,0≤B.activity i) (hp : rangeOf c p ≤ 12*R*N) :
    (∫ x,(∑ i∈region p (4*N),wipe H x i)^2 ∂(ground B H).law) ≤ 81*K*(N:ℝ)^4 := by
  have ht := ground_unpinned hg ha H (Pool.marker (region p (4*N)))
  simp_rw [←wipe_sum,Pool.marker_read] at ht
  exact ht.trans (h.local_cost hK hN hR hp)

end Debye.Pins
