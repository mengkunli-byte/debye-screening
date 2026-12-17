import DBTubePlane
/-! Discrete massive maximum principle on the actual rectangle. -/
open MeasureTheory Finset Real
open scoped Classical
noncomputable section
namespace Debye.Tube
open Grid Grid.Poisson RealBox

variable {N : ℕ} {K τ : ℝ}
def op (K τ : ℝ) (v : Point → ℝ) (p : Point) := τ*v p + K*lap v p

lemma ordered {v w : Point → ℝ} (hk : 0 < K) (ht : 0 < τ)
    (hop : ∀ i : Tiles N, op K τ v (pt i) ≤ op K τ w (pt i))
    (hw : ∀ z : Point, 0 ≤ z.1 → z.1 ≤ 13*N+1 → 0 ≤ z.2 → z.2 ≤ N+1 →
      (z.1=0 ∨ z.1=13*N+1 ∨ z.2=0 ∨ z.2=N+1) → v z ≤ w z)
    (i : Tiles N) : v (pt i) ≤ w (pt i) := by
  obtain ⟨a,ha,he⟩ := exists_max_image (domain N) (fun p => v p-w p) ⟨_,pt_mem i⟩
  by_contra! hx
  have h : 0 < v a-w a := (sub_pos.mpr hx).trans_le (he _ (pt_mem i))
  have hl := mem_domain.mp ha
  have h' (p : Point) (hp : Poisson.dist p a ≤ 1) : v p-w p ≤ v a-w a := by
    by_cases hu : p ∈ domain N
    · exact he p hu
    have hz := mt mem_domain.mpr hu
    simp only [Poisson.dist,max_le_iff,abs_le] at hp
    have ht₁ : a.1-1≤p.1 ∧ p.1≤a.1+1 := by
      exact_mod_cast (show (a.1:ℝ)-1 ≤ p.1 ∧ (p.1:ℝ) ≤ a.1+1 by
        constructor <;> linarith [hp.1.1,hp.1.2])
    have ht₂ : a.2-1≤p.2 ∧ p.2≤a.2+1 := by
      exact_mod_cast (show (a.2:ℝ)-1 ≤ p.2 ∧ (p.2:ℝ) ≤ a.2+1 by
        constructor <;> linarith [hp.2.1,hp.2.2])
    exact (sub_nonpos.mpr (hw p (by omega) (by omega) (by omega) (by omega)
      (by omega))).trans h.le
  obtain ⟨h1,h2,h3,h4⟩ := all_lt a _ h'
  have hh : lap w a ≤ lap v a := by
    unfold lap four
    linarith only [h1,h2,h3,h4]
  obtain ⟨j,_,rfl⟩ := mem_image.mp ha
  exact (not_lt_of_ge (hop j)) (add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left (sub_pos.mp h) ht) (mul_le_mul_of_nonneg_left hh hk.le))

variable {ι : Type} [Fintype ι] {B : RealBox ι} {I : ι → Prop}
  {e : Tiles N ≃ Subtype I} {d : ℝ}

def rod (e : Tiles N ≃ Subtype I) (j : Fin 13) : Module.Dual ℝ (InPatch I) :=
  ∑ i : Site N, LinearMap.proj (e (j,i))

omit [Fintype ι] in
lemma rod_at (e : Tiles N ≃ Subtype I) (j : Fin 13) (u : InPatch I) :
    rod e j u = ∑ i : Site N, u (e (j,i)) := by simp [rod]

def response (B : RealBox ι) (e : Tiles N ≃ Subtype I) (j : Fin 13) :=
  extField e (res B I (rod e j))

theorem Model.poisson (hm : Model B I d τ e) (h : B.Grounded) (j : Fin 13) (i : Tiles N) :
    op (stiffness d) τ (response B e j) (pt i) = if i.1=j then 1 else 0 := by
  let u := res B I (rod e j)
  let v : InPatch I := Pi.single (e i) 1
  have hx := hm u v
  rw [show form B I u = rod e j from res_eq B I h _,rod_at,
    sum_eq_single_of_mem i (mem_univ _)] at hx
  · have he : (∑ y : Site N, v (e (j,y))) = if i.1=j then 1 else 0 := by
      obtain ⟨k,z⟩ := i
      simp only [v,Pi.single_apply,e.injective.eq_iff,Prod.mk.injEq]
      by_cases hk : k = j <;> simp [hk,Ne.symm]
    rw [he, show v (e i) = 1 by simp [v],mul_one] at hx
    unfold op response
    rw [ext_at]
    exact hx.symm
  intro z _ hz
  simp [v,e.injective.eq_iff,hz]

lemma response_out (B : RealBox ι) (e : Tiles N ≃ Subtype I) (j : Fin 13) (p : Point)
    (hp : p.1=0 ∨ p.1=13*N+1 ∨ p.2=0 ∨ p.2=N+1) :
    response B e j p = 0 := ext_off _ _ (fun h => by have := mem_domain.mp h; omega)

lemma rod_res (B : RealBox ι) (e : Tiles N ≃ Subtype I) (j k : Fin 13) :
    rod e j (res B I (rod e k)) = ∑ i : Site N,response B e k (pt (j,i)) := by
  simp [rod_at,response]

def ceiling (N : ℕ) (K : ℝ) (p : Point) :=
  (p.2:ℝ) * (N+1-p.2) / (2*K)

lemma op_ceiling (hk : 0 < K) (ht : 0 < τ) (i : Tiles N) :
    1 ≤ op K τ (ceiling N K) (pt i) := by
  have hp := pt_bounds i
  have hn : 0 ≤ (pt i).2 := by omega
  have hb : ((pt i).2 : ℝ) ≤ N := by exact_mod_cast hp.2.2.2
  have he : K*lap (ceiling N K) (pt i) = 1 := by
    unfold lap four ceiling
    push_cast
    field_simp
    ring
  rw [op,he]
  exact le_add_of_nonneg_left (mul_nonneg ht.le (div_nonneg
    (mul_nonneg (by exact_mod_cast hn) (by linarith)) (by positivity)))

def high (K : ℝ) := 2/K

lemma Model.high (hm : Model B I d τ e) (h : B.Grounded) (hd : 0 < d)
    (ht : 0 < τ) (j : Fin 13) :
    var B I (rod e j) ≤ Tube.high (stiffness d) * ((N:ℝ)^2)^2 := by
  have hk : 0 < stiffness d := by unfold stiffness; positivity
  have hw : ∀i : Tiles N, response B e j (pt i) ≤ ceiling N (stiffness d) (pt i) := by
    apply ordered hk ht
    · intro i
      rw [hm.poisson h]
      exact le_trans (by split <;> norm_num) (op_ceiling hk ht i)
    intro p _ _ hy hy' hp
    rw [response_out B e j p hp]
    unfold ceiling
    apply div_nonneg _ (by positivity)
    exact mul_nonneg (by exact_mod_cast hy) (sub_nonneg.mpr (by exact_mod_cast hy'))
  rw [var,rod_res]
  have hb (i : Site N) (_ : i ∈ univ) :
      response B e j (pt (j,i)) ≤ Tube.high (stiffness d)*(N:ℝ)^2 := by
    apply (hw _).trans
    have hi := pt_bounds (j,i)
    let y := ((pt (j,i)).2:ℝ)
    have ha : 1 ≤ y := by unfold y; exact_mod_cast hi.2.2.1
    have hy : y ≤ N := by unfold y; exact_mod_cast hi.2.2.2
    change y*(N+1-y)/(2*stiffness d) ≤ 2/stiffness d*(N:ℝ)^2
    field_simp
    nlinarith [mul_le_mul hy (show N+1-y≤N by linarith) (by linarith) (by positivity)]
  apply (sum_le_sum hb).trans_eq
  simp [Site,nsmul_eq_mul]
  ring
end Debye.Tube
