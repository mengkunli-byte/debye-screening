import DBLogLimit

/-! The cutoff constant cancels exactly against charge neutrality. -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.Radial

variable {ι : Type} [Fintype ι] {a d : ℝ}

def potential (x : ι → Plane) (c : ι → ℝ) (d : ℝ) (ha : 0 < a) (n : ℕ) : Test :=
  comb (fun i => logTest (x i) ha n) (fun i => 2*d*c i)

def data (x : ι → Plane) (c : ι → ℝ) (a : ℝ) (v : Test) : ℝ :=
  ∑ i, c i * mean (x i) a v.1

def response (x : ι → Plane) (c : ι → ℝ) (a d : ℝ) : ℝ :=
  ∑ i, c i * ∑ j, 2*d*c j * -circLog a (x i) (x j)

lemma pairing_scale (hd : 0 < d) (c r : ℝ) :
    stiffness d * (2*d*c * (2*Real.pi*r)) = c*r := by
  unfold stiffness
  have := Real.pi_pos
  field_simp
  ring

lemma potential_weak (x : ι → Plane) (c : ι → ℝ) (ha : 0 < a) (hd : 0 < d) (v : Test) :
    Tendsto (fun n => stiffness d * pair (potential x c d ha n).1 v.1)
      atTop (𝓝 (data x c a v)) := by
  simp only [potential,pair_comb,data,mul_sum]
  apply tendsto_finsetSum
  intro i _
  simpa only [pairing_scale hd] using
    (((pair_weak (x i) ha v).const_mul (2*d*c i)).const_mul (stiffness d))

lemma neutral_limit {c L : ι → ℝ} {F : ι → ℕ → ℝ} (M : ℕ → ℝ)
    (hz : ∑ i, c i = 0) (h : ∀ i, Tendsto (fun n => F i n - M n) atTop (𝓝 (L i))) :
    Tendsto (fun n => ∑ i, c i * F i n) atTop (𝓝 (∑ i, c i * L i)) := by
  have ht := tendsto_finsetSum univ (fun i _ => (h i).const_mul (c i))
  apply ht.congr
  intro n
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hz,zero_mul,sub_zero]

lemma scale_zero {c : ι → ℝ} (d : ℝ) (hz : ∑ i, c i = 0) : ∑ i, 2*d*c i = 0 := by
  rw [← mul_sum,hz,mul_zero]

lemma potential_data (x : ι → Plane) (c : ι → ℝ) (ha : 0 < a) (d : ℝ) (hz : ∑ i, c i = 0) :
    Tendsto (fun n => data x c a (potential x c d ha n))
      atTop (𝓝 (response x c a d)) := by
  unfold data response
  apply tendsto_finsetSum
  intro i _
  apply Tendsto.const_mul
  let q := fun n j => logTest (x j) ha n
  have hh (n : ℕ) : mean (x i) a (potential x c d ha n).1 =
      ∑ j, 2*d*c j * mean (x i) a (q n j).1 :=
    avg_sum (x i) ha.le (fun j => (q n j).1) _ fun j => (q n j).2.1.continuous
  simp_rw [hh]
  exact neutral_limit (fun n => Real.log (rad n)) (scale_zero d hz)
    fun j => near_weak (x i) (x j) ha

lemma potential_energy (x : ι → Plane) (c : ι → ℝ) (ha : 0 < a) (hd : 0 < d)
    (hz : ∑ i, c i = 0) :
    Tendsto (fun n => stiffness d * pair (potential x c d ha n).1 (potential x c d ha n).1)
      atTop (𝓝 (response x c a d)) := by
  simp only [potential,pair_comb,mul_sum]
  unfold response
  apply tendsto_finsetSum
  intro i _
  have he (n : ℕ) : pair (logTest (x i) ha n).1 (potential x c d ha n).1 =
      ∑ j, 2*d*c j * pair (logTest (x i) ha n).1 (logTest (x j) ha n).1 := by
    rw [pair_symm,potential,pair_comb]
    exact sum_congr rfl fun j _ => congrArg _ (pair_symm _ _)
  have h := neutral_limit (F:=fun j n => pair (logTest (x i) ha n).1 (logTest (x j) ha n).1)
    (L:=fun j => 2*Real.pi * -circLog a (x i) (x j))
    (fun n => 2*Real.pi * Real.log (rad n)) (scale_zero d hz)
    (fun j => pair_cross (x i) (x j) ha)
  have hl : ∑ j, 2*d*c j * (2*Real.pi * -circLog a (x i) (x j)) =
      2*Real.pi * ∑ j, 2*d*c j * -circLog a (x i) (x j) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have h' := (h.const_mul (2*d*c i)).const_mul (stiffness d)
  rw [hl,pairing_scale hd] at h'
  apply h'.congr
  intro n
  rw [← he]
  rfl

end Debye.Radial
