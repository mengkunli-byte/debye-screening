import DBTubeStencil
/-! Quartic transverse barrier and a clipped convex longitudinal barrier. -/
open Finset Real
noncomputable section
namespace Debye.Tube
open Grid Grid.Poisson

def dd (f : ℤ → ℝ) (i : ℤ) := 2*f i - f (i+1) - f (i-1)
def profile (x : ℝ) := (x*(1-x))^2
def across (N : ℕ) (i : ℤ) := profile (i/(N+1:ℝ))
variable {N : ℕ} {K M τ : ℝ}

lemma across_nn (N : ℕ) (i : ℤ) : 0 ≤ across N i := sq_nonneg _

lemma across_le (i : ℤ) (hi : 0 ≤ i) (hi' : i≤N+1) : across N i ≤ 1 := by
  have h : 0 ≤ (i:ℝ)/(N+1:ℝ) := by positivity
  have h' : (i:ℝ)/(N+1:ℝ) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hi')
  exact pow_le_one₀ (mul_nonneg h (sub_nonneg.mpr h'))
    ((mul_le_of_le_one_left (sub_nonneg.mpr h') h').trans (sub_le_self _ h))

lemma across_edge {i : ℤ} (h : i = 0 ∨ i = N+1) : across N i = 0 := by
  rcases h with rfl|rfl <;> simp [across,profile,div_self (by positivity : (N:ℝ)+1≠0)]

lemma across_middle (i : ℤ) (hi : (N:ℤ)≤8*i) (hi' : 2*i≤N+1) (hN : 0<N) :
    1/1024 ≤ across N i := by
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hi₁ : (N:ℝ) ≤ 8*i := by exact_mod_cast hi
  have hi₂ : 2*(i:ℝ) ≤ N+1 := by exact_mod_cast hi'
  have h : 1/16 ≤ (i:ℝ)/(N+1:ℝ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have h' : (i:ℝ)/(N+1:ℝ) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hm := mul_le_mul h (show 1/2 ≤ 1-(i:ℝ)/(N+1:ℝ) by linarith) (by norm_num) (by linarith)
  exact le_trans (by norm_num : (1:ℝ)/1024 ≤ (1/16*(1/2))^2)
    (pow_le_pow_left₀ (by norm_num) hm 2)

lemma profile_diff (x h : ℝ) :
    2*profile x - profile (x+h) - profile (x-h) ≤ 18*h^2 * profile x := by
  unfold profile
  linarith only [sq_nonneg (h*(3*x*(1-x)-1)),sq_nonneg (h^2)]

lemma across_diff (i : ℤ) (hN : 0<N) :
    (N:ℝ)^2 * dd (across N) i ≤ 18 * across N i := by
  have he : dd (across N) i ≤ 18 * (1/((N:ℝ)+1))^2 * across N i := by
    simp only [dd,across,Int.cast_add,Int.cast_sub,Int.cast_one,add_div,sub_div]
    exact profile_diff _ _
  apply (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans
  rw [←mul_assoc,mul_left_comm]
  apply mul_le_mul_of_nonneg_right _ (across_nn _ _)
  have hu : (N:ℝ)^2*(1/((N:ℝ)+1))^2 ≤ 1 := by
    rw [←mul_pow,mul_one_div]
    exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  linarith only [hu]

def gate (N : ℕ) (i : ℤ) : ℝ := (max 0 ((i:ℝ) - (12*N+1)))^2

lemma gate_diff (i : ℤ) :
    -(dd (gate N) i) ≤ if 12*(N:ℤ)+1 ≤ i then 2 else 0 := by
  let v := (i:ℝ)-(12*N+1)
  have he : -(dd (gate N) i) = (max 0 (v+1))^2 + (max 0 (v-1))^2 - 2*(max 0 v)^2 := by
    unfold dd gate v
    push_cast
    rw [show (i:ℝ)+1-(12*N+1)=i-(12*N+1)+1 by ring,
      show (i:ℝ)-1-(12*N+1)=i-(12*N+1)-1 by ring]
    ring
  rw [he]
  split
  next h =>
    have hv : 0≤v := sub_nonneg.mpr (by exact_mod_cast h)
    rw [max_eq_right (by linarith : 0 ≤ v+1),max_eq_right hv]
    have hx : (max 0 (v-1))^2 ≤ (v-1)^2 := by
      rcases le_total 0 (v-1) with hh|hh
      · rw [max_eq_right hh]
      rw [max_eq_left hh,zero_pow (by decide)]
      exact sq_nonneg _
    linarith
  next h =>
    have hx : (i:ℝ) ≤ 12*N := by exact_mod_cast (show i ≤ 12*(N:ℤ) by omega)
    have hv : v ≤ -1 := by unfold v;linarith
    rw [max_eq_left (by linarith : v+1≤0),max_eq_left (by linarith : v-1≤0),
      max_eq_left (by linarith : v≤0)]
    norm_num
end Debye.Tube
