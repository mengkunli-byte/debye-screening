import DBPinBridge

/-! Zero pins as literal grounded finite boxes. The old coordinates
are retained as independent dummy Gaussians, never as cosine sites. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Pins
open RealBox

variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable (B : RealBox ι) (H : Finset ι)

def wipe (x : ι → ℝ) (i : ι) : ℝ := if i ∈ H then 0 else x i

omit [Fintype ι] in
lemma wipe_cont : Continuous (wipe H) := by
  apply continuous_pi
  intro i
  unfold wipe
  split <;> fun_prop

def extra (e : ι × ι) (i : ι) : ℝ :=
  if e.1 ∈ H then if e.2 ∈ H then 0 else if e.2=i then B.K else 0
  else if e.2 ∈ H then if e.1=i then B.K else 0 else 0

def ground : RealBox ι where
  bonds := B.bonds.filter (fun e => e.1 ∉ H ∧ e.2 ∉ H)
  K := B.K
  mass i := (if i ∈ H then 2 else B.mass i) + ∑ e ∈ B.bonds, extra B H e i
  activity i := if i ∈ H then 0 else B.activity i

omit [Fintype ι] in
lemma ground_positive (ha : ∀ i,0 ≤ B.activity i) : ∀ i,0 ≤ (ground B H).activity i := by
  intro i
  simp only [ground]
  split <;> first | exact ha _ | exact le_rfl

theorem ground_grounded (h : Admits B Hᶜ) : (ground B H).Grounded := by
  have he (e : ι × ι) (i : ι) : 0 ≤ extra B H e i := by
    unfold extra; split_ifs <;> first | exact h.1.le | exact le_rfl
  have ht (i : ι) : 0 ≤ ∑ e ∈ B.bonds, extra B H e i :=
    sum_nonneg fun e _ => he e i
  have hm (i : ι) : 0 ≤ (if i ∈ H then 2 else B.mass i) := by
    split <;> first | exact h.2.1 _ | norm_num
  refine ⟨h.1,fun i => add_nonneg (hm i) (ht i),?_⟩
  intro S hS hclosed
  by_contra! hx
  have hn (i : ι) (hi : i ∈ S) : i ∉ H := by
    intro hu
    have hh := hx i hi
    simp only [ground,hu,↓reduceIte] at hh
    linarith only [hh,ht i]
  have hz (i : ι) (hi : i ∈ S) (e : ι × ι) (he' : e ∈ B.bonds) :
      extra B H e i ≤ 0 :=
    (single_le_sum (f:=fun a => extra B H a i) (fun a _ => he a i) he').trans
      ((le_add_of_nonneg_left (hm i)).trans (hx i hi))
  obtain ⟨i,hi,hp⟩ := h.2.2 S hS (fun i hi => mem_compl.mpr (hn i hi)) (by
    intro e he'
    by_cases h₁ : e.1 ∈ H
    · constructor
      · exact fun hi => (hn _ hi h₁).elim
      intro hi
      have ht' := hz _ hi e he'
      simp only [extra,h₁,hn _ hi,↓reduceIte] at ht'
      exact (h.1.not_ge ht').elim
    by_cases h₂ : e.2 ∈ H
    · constructor
      · intro hi
        have ht' := hz _ hi e he'
        simp only [extra,h₁,h₂,↓reduceIte] at ht'
        exact (h.1.not_ge ht').elim
      exact fun hi => (hn _ hi h₂).elim
    exact hclosed e (mem_filter.mpr ⟨he',h₁,h₂⟩))
  have hh := hx i hi
  simp only [ground,hn i hi,↓reduceIte] at hh
  linarith only [hh,hp,ht i]

lemma q_ground (x : ι → ℝ) :
    (ground B H).q x = B.q (wipe H x) + 2*(∑ i ∈ H,x i ^ 2) := by
  have h₁ (i : ι) :
      (if i ∈ H then 2 else B.mass i) * x i ^ 2 =
      B.mass i * wipe H x i ^ 2 + (if i ∈ H then 2*x i^2 else 0) := by
    by_cases hi : i ∈ H <;> simp [hi,wipe]
  have h₂ (e : ι × ι) :
      (∑ i, extra B H e i * x i ^ 2) +
      (if e.1 ∉ H ∧ e.2 ∉ H then B.K*(x e.1-x e.2)^2 else 0) =
      B.K*(wipe H x e.1-wipe H x e.2)^2 := by
    by_cases hu : e.1 ∈ H <;> by_cases hv : e.2 ∈ H <;>
      simp [extra,hu,hv,wipe,ite_mul]
  simp only [q,ground,add_mul,h₁,sum_mul,sum_add_distrib,sum_filter]
  rw [sum_comm (s:=univ) (t:=B.bonds)]
  have h₃ : (∑ i, if i ∈ H then 2 * x i ^ 2 else 0) = 2*(∑ i ∈ H, x i ^ 2) := by
    rw [←sum_filter,mul_sum,filter_mem_eq_inter,univ_inter]
  rw [h₃]
  simp_rw [← h₂,sum_add_distrib]
  ring

lemma phase_ground (x : ι → ℝ) :
    (ground B H).phaseSum x = B.phaseSum (wipe H x) - ∑ i ∈ H,B.activity i := by
  rw [phaseSum,phaseSum,eq_sub_iff_add_eq]
  have he : (∑ i ∈ H,B.activity i) = ∑ i, if i∈H then B.activity i else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter]
  rw [he,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i∈H <;> simp [ground,wipe,hi]

theorem weight_ground (x : ι → ℝ) :
    (ground B H).weight x =
      Real.exp (-(∑ i ∈ H,B.activity i) - ∑ i ∈ H,x i ^ 2) * B.weight (wipe H x) := by
  rw [weight,weight,q_ground,phase_ground,←Real.exp_add]
  congr 1;ring

end Debye.Pins
