import DBTubeProfile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! A contrast on the tube of fixed aspect ratio. -/
open Real
noncomputable section
namespace Debye.Tube
open Grid Grid.Poisson
variable {N : ℕ} {K : ℝ}

lemma exp_pair {x : ℝ} (hx : 0 ≤ x) :
    x^2 ≤ exp x + exp (-x) - 2 := by
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ x/2)
    (Real.self_le_sinh_iff.mpr (by positivity)) 2
  have hp : exp x = exp (x/2) ^ 2 := by
    rw [sq,←Real.exp_add,add_halves]
  have hn : exp (-x) = exp (-(x/2)) ^ 2 := by
    rw [sq,←Real.exp_add,←neg_add,add_halves]
  have hc : exp (x/2)*exp (-(x/2)) = 1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [Real.sinh_eq] at hs
  linarith only [hs,hp,hn,hc]

def rapid (K : ℝ) := 20+1/K

lemma rapid_one (hk : 0<K) : 1 ≤ rapid K := by
  unfold rapid
  linarith [one_div_pos.mpr hk]

lemma rapid_enough (hk : 0<K) : 1+18*K ≤ K*(rapid K)^2 := by
  have he : K * rapid K = 20*K+1 := by
    unfold rapid
    field_simp
  exact le_trans (by linarith only [hk,he] : 1+18*K ≤ K*rapid K)
    (mul_le_mul_of_nonneg_left (le_self_pow₀ (rapid_one hk) (by decide : (2:ℕ)≠0)) hk.le)

def big (K : ℝ) := exp (14 * rapid K)
def rise (N : ℕ) (K : ℝ) (i : ℤ) := exp (rapid K * i / N)
def raw (N : ℕ) (K : ℝ) (i : ℤ) := rise N K i - 1 - big K * gate N i / (N:ℝ)^2
def along (N : ℕ) (K : ℝ) (i : ℤ) := max 0 (raw N K i)
def cut (N : ℕ) (i : ℤ) : ℝ := if 12*(N:ℤ)+1 ≤ i then 1 else 0

lemma big_pos (K : ℝ) : 0 < big K := exp_pos _
lemma cut_nn (N : ℕ) (i : ℤ) : 0 ≤ cut N i := by unfold cut;split <;> norm_num

lemma rise_diff (i : ℤ) (hn : 0<N) (hk : 0<K) :
    (N:ℝ)^2 * dd (rise N K) i ≤ - (rapid K)^2 * rise N K i := by
  have h : 0 ≤ rapid K/N := div_nonneg (zero_le_one.trans (rapid_one hk)) (by positivity)
  have he : rise N K (i+1) = rise N K i * exp (rapid K/N) := by
    rw [rise,rise,←Real.exp_add]
    congr 1;push_cast;ring
  have he' : rise N K (i-1) = rise N K i * exp (-(rapid K/N)) := by
    rw [rise,rise,←Real.exp_add]
    congr 1;push_cast;ring
  rw [dd,he,he']
  have hh := mul_le_mul_of_nonneg_left (exp_pair h)
    (show 0 ≤ (N:ℝ)^2 * rise N K i by unfold rise;positivity)
  have hv : (N:ℝ)^2 * rise N K i * (rapid K/N)^2 = (rapid K)^2*rise N K i := by
    field_simp
  rw [hv] at hh
  linarith only [hh]

lemma raw_diff (i : ℤ) (hn : 0<N) (hk : 0<K) :
    (N:ℝ)^2 * dd (raw N K) i ≤ -(rapid K)^2 * rise N K i + 2 * big K * cut N i := by
  have hw : (N:ℝ)^2 * dd (raw N K) i =
      (N:ℝ)^2 * dd (rise N K) i + big K * (- dd (gate N) i) := by
    unfold dd raw
    field_simp
    ring
  rw [hw]
  apply add_le_add (rise_diff i hn hk)
  apply (mul_le_mul_of_nonneg_left (gate_diff _) (big_pos _).le).trans_eq
  unfold cut
  split <;> ring

lemma along_diff (i : ℤ) (hn : 0<N) (hk : 0<K) :
    (1+18*K) * along N K i + K * ((N:ℝ)^2 * dd (along N K) i)
       ≤ 2 * K * big K * cut N i := by
  have hb := big_pos K
  have hc := cut_nn N i
  by_cases h : 0 ≤ raw N K i
  · have he : dd (along N K) i ≤ dd (raw N K) i := by
      unfold dd along
      rw [max_eq_right h]
      gcongr <;> exact le_max_right _ _
    have ht : along N K i ≤ rise N K i := by
      rw [along,max_eq_right h,raw]
      exact (sub_le_self _ (by unfold gate;positivity)).trans (sub_le_self _ zero_le_one)
    have hm := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans
        (raw_diff i hn hk)) hk.le
    have hu := mul_le_mul (rapid_enough hk) ht (le_max_left _ _) (by positivity)
    linarith only [hm,hu]
  have hv : along N K i = 0 := max_eq_left (le_of_not_ge h)
  have ht : dd (along N K) i ≤ 0 := by
    rw [dd,hv]
    linarith [show 0 ≤ along N K (i+1) from le_max_left _ _,
      show 0 ≤ along N K (i-1) from le_max_left _ _]
  rw [hv,mul_zero,zero_add]
  exact (mul_nonpos_of_nonneg_of_nonpos hk.le
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ht)).trans (by positivity)

lemma along_zero (hn : 0<N) (hk : 0<K) {i : ℤ} (h : i=0 ∨ i=13*(N:ℤ)+1) :
    along N K i = 0 := by
  rcases h with rfl|rfl
  · simp [along,raw,rise,gate]
    have := big_pos K
    positivity
  have hg : gate N (13*(N:ℤ)+1) = (N:ℝ)^2 := by
    unfold gate
    push_cast
    rw [show 13*(N:ℝ)+1-(12*N+1)=N by ring,max_eq_right (by positivity)]
  have hb : rise N K (13*(N:ℤ)+1) ≤ big K := by
    unfold rise big
    rw [Real.exp_le_exp,div_le_iff₀ (by positivity),mul_assoc,mul_comm 14]
    push_cast
    have ht : 13*(N:ℝ)+1 ≤ 14*N := by
      have : 1 ≤ (N:ℝ) := by exact_mod_cast hn
      linarith
    linarith [mul_le_mul_of_nonneg_left ht (zero_le_one.trans (rapid_one hk))]
  rw [along,raw,hg,mul_div_cancel_right₀ _ (by positivity)]
  exact max_eq_left (by linarith)

lemma along_start (i : ℤ) (hi : (N:ℤ)≤8*i) (hi' : i ≤ N) (hN : 0<N) (hk : 0<K) :
    1/8 ≤ along N K i := by
  have hi₁ : (N:ℝ) ≤ 8*i := by exact_mod_cast hi
  have hi₂ : (i:ℝ) ≤ N := by exact_mod_cast hi'
  have hg : gate N i = 0 := by
    unfold gate
    rw [max_eq_left (by linarith [Nat.cast_nonneg (α:=ℝ) N])]
    norm_num
  have hv : 1/8 ≤ rapid K*i/N := by
    rw [le_div_iff₀ (by positivity)]
    have hn : 0 ≤ (i:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) N]
    linarith [mul_le_mul_of_nonneg_right (rapid_one hk) hn]
  apply le_max_of_le_right
  rw [raw,hg,mul_zero,zero_div,sub_zero,rise]
  linarith [Real.add_one_le_exp (rapid K*i/N)]

end Debye.Tube
