import DBMassContact
import DBMassPoint
import DBSlices

/-! Removing the weak mass on favourable multiples. The inner mesh limit
and the outer exhaustion are kept in their original order. -/
noncomputable section
open MeasureTheory Real Finset Filter
namespace Debye.Mass
open Grid RealBox Cross
variable {n N B r : ℕ} {d C A I ε bK : ℝ}

lemma coarse_kernel (hd : 0 < d) (hN : 0 < N) (hn : N ≤ n) :
    ∃ L : ℝ,Sized n d (stiffness d/(N:ℝ)^2) (9*(N:ℝ)^2/(stiffness d)^2) L := by
  have hk : 0 < stiffness d := by unfold stiffness;positivity
  let h := stiffness d/(N:ℝ)^2
  let U := 9*(N:ℝ)^2/(stiffness d)^2
  have hh : 0<h := by unfold h;positivity
  have hu : 0<U := by unfold U;positivity
  refine ⟨(h^2*U)⁻¹,sized_of hd hh (r:=N) (by positivity) (by exact_mod_cast hn)
    (div_mul_cancel₀ _ (by positivity)) hu ?_ (mul_inv_cancel₀ (by positivity))⟩
  apply le_of_eq
  field_simp

lemma remove_at (hd : 0 < d) (hC : 0 < C) (hA : 0 < A) (hε : 0 < ε)
    (hB : 0 < B) (hr : 0 < r) (hN : 16 ≤ N)
    (ha : SLoss d 1 bK C)
    (h₁ : ∀ n : ℕ,N ≤ n → ∀ t:ℝ,0<t → t≤(mesh N)^2 →
      Stamp n d (act d 1 bK (mesh N)) t (A/(N:ℝ)^2))
    (h₂ : let p := centerPin (B*r*N)
          let a := act d 1 bK (mesh N)
          (∫ x,a * ∑ i,cos (x i) ∂freeLaw p d (nextZ d r * a)) -
          (∫ x,a * ∑ i,cos (x i) ∂freeLaw p d a) ≤ I*r)
    (h₃ : feasible d C A I ε B r N) (f : Heights (side (B*r*N)) → ℝ)
    (hf : Measurable f) (h01 : ∀ x,0 ≤ f x ∧ f x ≤ 1) :
    (∫ x,f (principalLift univ (π/4) x) ∂reference d 1 bK (B*r) N) ≤
      (∫ x,f x ∂(massive d 1 bK (B*r) N).law) + ε := by
  let n := side (B*r*N)
  have hn : N ≤ n :=
    (Nat.le_mul_of_pos_left N (by positivity : 0<B*r)).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 48)).trans (Nat.le_succ _))
  have hN' : 0<N := by omega
  let : NeZero n := ⟨by omega⟩
  let p := centerPin (B*r*N)
  let a := act d 1 bK (mesh N)
  let t := heat (B*r)*(mesh N)^2
  have hat : 0≤a := by unfold a act amplitude mesh; positivity
  have ht : 0<t := mul_pos (heat_pos (by positivity)) (by unfold mesh;positivity)
  have hX : 0 ≤ C*N^2 := by positivity
  have hD : 0 ≤ A/(N:ℝ)^2 := by positivity
  have h₀ : 0 < stiffness d/(N:ℝ)^2 := by unfold stiffness;positivity
  have hl : ∀ s : ℝ,0<s → Quiet (box n d a s .N).law (C*N^2) :=
    fun _ hs => quiet_act ha hd zero_lt_one hN hn hs
  have hθ := theta_cost ha hN hn p
  obtain ⟨hy,hy',ht',l,h,U,L,η,T,hlp,hln,hh,heq,hu,hup,hL,hT,hT',htd,he,he',hbudget⟩ := h₃
  have hc := h₁ n hn t ht ht'
  obtain ⟨L₀,hg⟩ := coarse_kernel hd hN' hn
  have hR := contact_cap p hd h₀ ht hat hy hy' hl hX hg hD hc hθ h₂
  have hw := sized_of hd hh hlp hln heq hu hup hL
  have hV := fine_free p hd hh ht hat hl hX hw hD hc hT hT' htd he he' hR
  apply transfer p hd hat ht hε _ f hf h01
  refine le_trans ?_ hbudget
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add hV (mul_le_mul_of_nonneg_left hθ (by positivity))) (by positivity))

theorem slices_of (hd : 0 < d) (hd1 : d < 1) (hC : 0 < C)
    (ha : SLoss d 1 bK C) (hi : SmallIncrement d bK)
    (ht : ∀ {A I ε : ℝ} {B : ℕ}, 0 < A → 0 < I → 0 < ε → 0 < B →
      ∀ᶠ r:ℕ in atTop,∀ᶠ N:ℕ in atTop,feasible d C A I ε B r N) :
    Slices d 1 bK := by
  obtain ⟨A,hA,hp⟩ := single hd hd1 bK
  intro B hB ε hε
  obtain ⟨I,hI,hfreq⟩ := hi B hB
  apply (hfreq.and_eventually ((ht hA hI hε hB).and (eventually_gt_atTop 0))).mono
  rintro r ⟨hr,hv,hr'⟩
  filter_upwards [hr,hv,eventually_ge_atTop 16] with N hN hf hN'
  exact remove_at hd hC hA hε hB hr' hN' ha (fun n => hp N n hN') hN hf

end Debye.Mass
#print axioms Debye.Mass.slices_of
