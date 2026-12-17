import DBCloud
open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
noncomputable section
namespace Debye.Recovery
variable {m J k j : ℕ} {U V : Plane}

def Aligned (m J:ℕ) (x:Plane) :=
   ∀ a:Fin 2, ∃ y:ℕ, x a = (2:ℝ)^J*y ∧ x a ≤ m

lemma grid_at (i:Square k) (a:Fin 2) :
    ∃ t:ℕ, grid 1 k i a = t ∧ t < k := by
  fin_cases a
  · exact ⟨i.1.val,by simp [grid], i.1.isLt⟩
  · exact ⟨i.2.val,by simp [grid], i.2.isLt⟩

lemma aligned_norm (hu:Aligned m J U) : ‖U‖ ≤ 2*(m:ℝ) := by
  obtain ⟨i,hi,h⟩ := hu 0
  obtain ⟨j,hj,h'⟩ := hu 1
  have he : U = EuclideanSpace.single 0 (U 0)+EuclideanSpace.single 1 (U 1) := by
    ext a; fin_cases a <;> simp
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [PiLp.norm_single,PiLp.norm_single,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by rw [hi]; positivity),abs_of_nonneg (by rw [hj]; positivity)]
  linarith

lemma aligned_mix (hu:Aligned m J U) (hv:Aligned m J V) (hj:j<J)
    {r:ℕ} (hr:r≤2*2^j) (a:Fin 2) :
    ∃ t:ℕ, (U + r • stepVector (V-U) j) a = t ∧ t≤m := by
  obtain ⟨i,hi,h⟩ := hu a
  obtain ⟨l,hl,h'⟩ := hv a
  have hd : (2:ℝ)^J = 2*2^j*2^(J-(j+1)) := by
    rw [mul_comm 2, ←pow_succ,←pow_add, Nat.add_sub_of_le hj]
  let t := ((2*2^j-r)*i+r*l)*2^(J-(j+1))
  have he : (U + r • stepVector (V-U) j) a = (t:ℝ) := by
    simp only [stepVector, PiLp.add_apply, PiLp.sub_apply,PiLp.smul_apply,
       nsmul_eq_mul, smul_eq_mul,t, Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
       Nat.cast_sub hr, Nat.cast_ofNat, hi, hl,hd]
    field_simp; ring
  refine ⟨t,he,?_⟩
  have h1 : (r:ℝ)≤2*2^j := by exact_mod_cast hr
  have ht : (t:ℝ)≤m := by
    rw [←he]
    simp only [stepVector, PiLp.add_apply, PiLp.sub_apply,PiLp.smul_apply,
       nsmul_eq_mul,smul_eq_mul]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h1),
      mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α:=ℝ) r)]
  exact_mod_cast ht

lemma mem_cloud {u:Plane} (h:∀a:Fin 2,∃t:ℕ,u a=t ∧ t<4*m) : u ∈ cloud m := by
  obtain ⟨i,hi,hi'⟩ := h 0
  obtain ⟨j,hj,hj'⟩ := h 1
  refine ⟨(⟨i,hi'⟩,⟨j,hj'⟩),?_⟩
  ext a
  fin_cases a <;> simp [grid,hi,hj]

theorem cloud_visits (hk:k≤m) (hu:Aligned m J U) (hv:Aligned m J V) :
    Visits (cloud m) (fun i => grid 1 k i+U) (V-U) 1 J := by
  intro j hj
  have hw : width 1 (radius (V-U) j) ≤ m := by
    apply Nat.ceil_le.mpr
    rw [radius,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    have h2 := one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=j)
    nlinarith [norm_sub_le V U,aligned_norm hu,aligned_norm hv]
  constructor
  · intro t ht i
    apply mem_cloud
    intro a
    obtain ⟨s,hs,hs'⟩ := grid_at i a
    obtain ⟨r,hr,hr'⟩ := aligned_mix hu hv hj (r:=2*t) (by omega) a
    refine ⟨s+r,?_,by omega⟩
    rw [Nat.cast_add,←hs,←hr]
    simp only [trail,nsmul_add, mul_comm 2 t,mul_smul, two_smul,add_assoc,PiLp.add_apply]
  · intro t ht i l
    apply mem_cloud
    intro a
    obtain ⟨s,hs,hs'⟩ := grid_at i a
    obtain ⟨q,hq,hq'⟩ := grid_at l a
    obtain ⟨r,hr,hr'⟩ := aligned_mix hu hv hj (r:=2*t+1) (by omega) a
    refine ⟨s+q+r,?_,by omega⟩
    rw [Nat.cast_add,Nat.cast_add,←hs,←hr,←hq]
    simp only [trail,nsmul_add, succ_nsmul, mul_comm 2 t,mul_smul, two_smul,
      add_assoc, PiLp.add_apply]
    abel

end Debye.Recovery
