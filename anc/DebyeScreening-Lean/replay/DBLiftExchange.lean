import DBLiftOpt

/-! Component removal and exchange for the exact discrete optimizer. -/
open Finset
noncomputable section
namespace Debye.Lift
open Grid
variable {m : ℕ} {E F T : Finset (Edge m)} {d : Data m}

def Potential (E : Finset (Edge m)) (f : Data m) := ∃ p : Pot m, ∀ e ∈ E, grad p e = f e

lemma removal (h : Potential E (mask T (best E d))) :
    size (mask T (best E d)) ≤ 2 * size (mask (T ∩ E) d) := by
  obtain ⟨p,hp⟩ := h
  have hh := size_mono (minimum E d (opt E d - p))
  have hk : size (mask T (best E d)) + size (residual E d (opt E d - p)) ≤
      size (mask (T ∩ E) d) * 2 + size (residual E d (opt E d)) := by
    simp only [size,← sum_add_distrib,sum_mul]
    refine sum_le_sum fun e _ => ?_
    by_cases he : e ∈ E
    · have hu := hp e he
      by_cases ht : e ∈ T
      · have hw : grad (opt E d-p) e = 0 := by
          simp only [mask,ht,ite_true,best_in he] at hu
          rw [show grad (opt E d - p) e = grad (opt E d) e - grad p e from by
            simp only [grad,Pi.sub_apply];ring,hu,sub_self]
        simp only [mask,residual,he,ht,mem_inter,and_self,ite_true,Pi.sub_apply,hw,best_in he]
        omega
      · have hw : grad (opt E d-p) e = grad (opt E d) e := by
          simp only [mask,ht,ite_false] at hu
          rw [show grad (opt E d - p) e = grad (opt E d) e - grad p e from by
            simp only [grad,Pi.sub_apply];ring,hu,sub_zero]
        simp [mask,residual,ht,he,hw]
    · simp [mask,residual,he,best_out he]
  omega

lemma swap (hF : F ⊆ E) (hsub : ∀ e ∈ E, e ∈ T → e ∈ F)
    (hE : Potential E (mask T (best E d))) (hG : Potential E (mask T (best F d))) :
    ∀ e ∈ T, best E d e = best F d e := by
  obtain ⟨u,hu⟩ := hE
  obtain ⟨v,hv⟩ := hG
  have he := exchange (minimum E d (opt E d - u + v)) (minimum F d (opt F d - v + u))
  have hx : residual E d (opt E d) = residual E d (opt E d - u + v) := by
    apply he
    intro e
    by_cases h : e ∈ E
    · have h₁ := hu e h
      have h₂ := hv e h
      by_cases hc : e ∈ T
      · have hf := hsub e h hc
        right
        simp only [mask,hc,ite_true,best_in h,best_in hf,grad] at h₁ h₂
        simp only [residual,mask,h,hf,ite_true,Pi.sub_apply,Pi.add_apply,grad]
        constructor <;> omega
      · left
        simp only [mask,hc,ite_false,grad] at h₁ h₂
        simp only [residual,mask,h,ite_true,Pi.sub_apply,Pi.add_apply,grad]
        constructor
        · omega
        · split <;> omega
    · left
      simp [residual,mask,h,mt (@hF e) h]
  intro e hc
  by_cases h : e ∈ E
  · have hf := hsub e h hc
    have h₁ := hu e h
    have h₂ := hv e h
    have h₃ := congrFun hx e
    simp only [mask,hc,ite_true,best_in h,best_in hf,grad] at h₁ h₂
    simp only [residual,mask,h,ite_true,Pi.sub_apply,Pi.add_apply,grad] at h₃
    rw [best_in h,best_in hf]
    unfold grad
    omega
  · rw [best_out h,best_out (mt (@hF e) h)]

end Debye.Lift
