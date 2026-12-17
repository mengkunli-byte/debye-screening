import DBCrossing

/-!
# The dyadic no-crossing limit with fixed scales before mesh refinement

The number of levels, the slope net and the strip width ratio are chosen
before taking r large. All tests can be applied on a *finite* mesh.
-/

noncomputable section
open Finset MeasureTheory
namespace Debye.Cross

structure Schedule (B : ℕ) (K C ε : ℝ) where
  G : Gauge
  H : ℕ
  P : ℕ
  L : ℕ
  N : ℕ
  height : (B:ℝ) < H*G.η
  ready : ∀ r : ℕ, N ≤ r → 2^(L+G.K) ∣ r → G.Ready r H P L
  price : useCost C K G.η ≤ 1
  long : 128*K*B^2 ≤ ε*G.M^2
  tiny : ((B:ℝ)+1)*(H*(8*P*useCost C K G.η^2)^L) ≤ ε/2

lemma schedule_exists (B : ℕ) {K C ε : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hε : 0 < ε) : Nonempty (Schedule B K C ε) := by
  let M := 1 + 128*K*(B:ℝ)^2/ε
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hm : 0 < M := by linarith
  let D := C*(184000000*K)
  have hD : 0 ≤ D := by unfold D; positivity
  let η := min (1/2000:ℝ) (1/(16*(2*M+1)*((D+1)^2)))
  have he : 0 < η := by unfold η; positivity
  have he' : η ≤ 1/2000 := min_le_left _ _
  have hn : η*(16*(2*M+1)*(D+1)^2) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (4*M/η) (by norm_num : (1:ℝ)<2)
  let G : Gauge := ⟨M,η,k,hm,he,
      by rw [mul_comm η]; exact ((div_lt_iff₀ he).mp hk).le⟩
  let P := ⌊2*M/η⌋₊ + 1
  have hp : 2*M < P*η := (div_lt_iff₀ he).mp
    (by unfold P; push_cast; exact Nat.lt_floor_add_one _)
  have hp' : (P:ℝ)*η ≤ 2*M+1 := by
    unfold P; push_cast
    linarith [(le_div_iff₀ he).mp (Nat.floor_le (by positivity : 0 ≤ 2*M/η))]
  have hc : 8*P*useCost C K η ^ 2 ≤ 1/2 := by
    have h0 := mul_le_mul_of_nonneg_right hp' (by positivity : 0 ≤ 16*η*D^2)
    have h1 := mul_le_mul_of_nonneg_left
      (by nlinarith : D^2 ≤ (D+1)^2) (by positivity : 0 ≤ η*(16*(2*M+1)))
    rw [show useCost C K η = D*η by unfold useCost D; ring]
    linarith
  obtain ⟨H,hH⟩ := exists_nat_gt ((B:ℝ)/η)
  obtain ⟨L₁,hL₁⟩ := exists_pow_lt_of_lt_one (by positivity :
    0 < ε/(2*((B:ℝ)+1)*(H+1))) (by norm_num : (1:ℝ)/2 < 1)
  obtain ⟨L₂,hL₂⟩ := exists_nat_gt (4*(G.d*(2*G.K)+G.w*G.M/8))
  let L := L₁+L₂
  obtain ⟨l,hl⟩ := exists_nat_gt (2*(1+M)/η)
  refine ⟨⟨G,H,P,L,l*2^L,(div_lt_iff₀ he).mp hH,?_,?_,?_,?_⟩⟩
  · intro r hN hdiv
    refine ⟨he',?_,?_,hdiv,hp⟩
    · have hx : (l:ℝ) ≤ ↑(r/2^L:ℕ) := Nat.cast_le.mpr
        ((Nat.le_div_iff_mul_le (by positivity)).mpr hN)
      exact le_trans ((div_lt_iff₀ he).mp hl).le
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hx he.le)
    · unfold L; push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) L₁]
  · have hp1 : 1 ≤ (P:ℝ) := by unfold P; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) ⌊2*M/η⌋₊]
    change useCost C K η ≤ 1
    nlinarith [mul_le_mul_of_nonneg_right hp1 (sq_nonneg (useCost C K η))]
  · change 128*K*(B:ℝ)^2 ≤ ε*M^2
    have h := (div_le_iff₀ hε).mp (show 128*K*(B:ℝ)^2/ε ≤ M by unfold M; linarith)
    rw [mul_comm ε]
    exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith) hε.le)
  · have hx : 0 ≤ 8*P*useCost C K η ^ 2 := by positivity
    have hy := (pow_le_pow_left₀ hx hc L).trans (pow_le_pow_of_le_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (show L₁ ≤ L by unfold L; omega))
    have ht := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ ((B:ℝ)+1)*H)
    have hu := (lt_div_iff₀ (by positivity)).mp hL₁
    change ((B:ℝ)+1)*(H*(8*P*useCost C K η^2)^L) ≤ ε/2
    linarith [show 0 ≤ ((B:ℝ)+1)*(1/2:ℝ)^L₁ by positivity]

def Wide (E : Finset Cell) (B r : ℕ) :=
  (E.card:ℝ) ≤ (B:ℝ)^2*r^2 ∧ ∀ z ∈ E, z.1 ≤ B*r ∧ z.2 ≤ B*r

variable {B : ℕ} {K C ε : ℝ} {Ω Ψ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ψ] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Strip → Set Ω} {Q : Strip → Trial Ψ} {X : Cell → Cell → Set Ω}
    {E : Finset Cell} {r : ℕ}

theorem Schedule.bound (S : Schedule B K C ε) (hr : S.N ≤ r)
    (hd : 2^(S.L+S.G.K) ∣ r) (h : Compare μ A Q E S.G.η r S.L K C)
    (hc : PairControl μ X E K) (he : Wide E B r) {W : Set Ω}
    (hw : ∀ ω ∈ W, ∃ w n, PathOver X E A S.G.η ω w n ∧
      ∃ u ∈ Active w n, ∃ v ∈ Active w n, u.1+2*r ≤ v.1) :
    μ.real W ≤ ε := by
  let J := (range (B+1)).image fun j => j*r
  have hr' := S.ready r hr hd
  have hp : 0 < r := by
    have h0 := (hr'.lower (Nat.zero_le S.L)).1
    simp only [pow_zero,Nat.div_one] at h0
    omega
  have hm : ∀ z ∈ E, (z.2:ℝ) < S.H*(S.G.η*r) := by
    intro z hz
    have h0 : (z.2:ℝ) ≤ B*(r:ℝ) := by exact_mod_cast (he.2 z hz).2
    rw [← mul_assoc]
    exact h0.trans_lt (mul_lt_mul_of_pos_right S.height (by positivity))
  have h0 : μ.real W ≤ K*E.card/(S.G.M*r/8)^2 +
      J.card*(S.H*(8*S.P*useCost C K S.G.η ^ 2)^S.L) := by
    apply no_crossing h hr' hc S.price hm J
    intro ω hω
    obtain ⟨w,n,hh,u,hu,v,hv,hdist⟩ := hw ω hω
    have hu' : u.1 < B*r := by have := (he.2 _ ((active_in hh.1).1 hv)).1; omega
    refine ⟨w,n,hh,(u.1/r+1)*r, mem_image.mpr
      ⟨u.1/r+1,mem_range.mpr (Nat.succ_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr hu')),rfl⟩,
      u,hu,v,hv,?_,?_⟩
    · rw [mul_comm]
      exact (Nat.lt_mul_div_succ _ hp).le
    · rw [add_mul,one_mul]
      have := Nat.div_mul_le_self u.1 r
      omega
  apply h0.trans
  apply le_trans _ (show ε/2+ε/2 ≤ ε by linarith)
  apply add_le_add
  · have := S.G.Mpos
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left he.1 hc.nonneg
    have h2 := mul_le_mul_of_nonneg_right S.long (sq_nonneg (r:ℝ))
    linarith
  · have hJ : (J.card:ℝ) ≤ (B:ℝ)+1 := by
      exact_mod_cast (show J.card ≤ B+1 from card_image_le.trans (card_range _).le)
    exact le_trans (mul_le_mul_of_nonneg_right hJ (by positivity)) S.tiny

theorem Schedule.start (S : Schedule B K C ε) {m t : ℕ} (ht : 0 < t)
    (hm : max S.N (S.L+S.G.K) ≤ m) :
    S.N ≤ t*2^m ∧ 2^(S.L+S.G.K) ∣ t*2^m := by
  obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
  exact ⟨hm₁.trans ((Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_left _ ht)),
    (Nat.pow_dvd_pow 2 hm₂).mul_left _⟩

end Debye.Cross
