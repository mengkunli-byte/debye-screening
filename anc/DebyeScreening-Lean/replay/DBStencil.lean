import DBTaylorGrid
import DBMassCoercive
/-! Exact nearest-neighbour identities. The orientation of the two grid
edges in the action is retained throughout. -/
open Finset Filter Topology
noncomputable section
namespace Debye.Grid

variable {n : ℕ}
def form (u v : Heights n) := ∑ e ∈ bonds n, (u e.1 - u e.2) * (v e.1 - v e.2)

def Δ0 (f : Heights n) (i : Site n) :=
   (∑ j, if step i j then f i - f j else 0) +
    ∑ j, if step j i then f i - f j else 0

lemma Δ0_pair (f u : Heights n) : form f u = ∑ i, Δ0 f i * u i := by
  simp only [Δ0,add_mul, sum_mul,ite_mul,zero_mul,sum_add_distrib]
  rw [sum_comm (f:=fun i j => if step j i then (f i-f j)*u i else 0),← sum_add_distrib]
  rw [form,bonds,sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split <;> ring

lemma form_grid {d : ℝ} {b : Wall} {t : Heights n}
    (h : ∀ i, groundedEnds i ≠ 0 → t i = 0) (u : Heights n) :
    (box n d 0 0 b).polar t u = stiffness d * form t u := by
  have hh : (∑ i, (box n d 0 0 b).mass i * t i * u i) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases hg : groundedEnds i = 0
    · simp [box,hg]
    · simp [h i hg]
  rw [RealBox.polar,hh,zero_add]
  simp only [box,form,mul_sum,mul_assoc]

lemma polar_center (b : Wall) (d : ℝ) (x u : Heights n) :
    (box n d 0 0 b).polar x (centerAt b u) = (box n d 0 0 b).polar x u := by
  by_cases h : b = .D
  · rw [centerAt,ite_eq_left h]
  simp [RealBox.polar,centerAt,box,h,centered,sub_sub_sub_cancel_right]

lemma inside4 {i : Site n} (h : groundedEnds i = 0) (f : Heights n) :
    ∃ E W N S : Site n,
       (E.1.val = i.1.val+1 ∧ E.2.val = i.2.val) ∧
       (W.1.val+1 = i.1.val ∧ W.2.val = i.2.val) ∧
       (N.2.val = i.2.val+1 ∧ N.1.val = i.1.val) ∧
       (S.2.val+1 = i.2.val ∧ S.1.val = i.1.val) ∧
       Δ0 f i = 4*f i - f E - f W - f N - f S := by
  simp only [groundedEnds,Nat.add_eq_zero_iff,ite_eq_right_iff,one_ne_zero,imp_false] at h
  let E : Site n := (⟨i.1.val+1,by omega⟩,i.2)
  let W : Site n := (⟨i.1.val-1,by omega⟩,i.2)
  let N : Site n := (i.1,⟨i.2.val+1,by omega⟩)
  let S : Site n := (i.1,⟨i.2.val-1,by omega⟩)
  have h₁ (j : Site n) :
      (if step i j then f i - f j else 0) =
      (if j = E then f i-f j else 0) + if j=N then f i-f j else 0 := by
    split <;> split <;> split <;> first | ring1 | exfalso; simp only [step,E,N,Prod.ext_iff,Fin.ext_iff] at *; omega
  have h₂ (j : Site n) :
      (if step j i then f i - f j else 0) =
      (if j = W then f i-f j else 0) + if j=S then f i-f j else 0 := by
    split <;> split <;> split <;> first | ring1 | exfalso; simp only [step,W,S,Prod.ext_iff,Fin.ext_iff] at *; omega
  refine ⟨E,W,N,S,⟨rfl,rfl⟩,⟨Nat.sub_add_cancel (by omega),rfl⟩,⟨rfl,rfl⟩,
    ⟨Nat.sub_add_cancel (by omega),rfl⟩,?_⟩
  simp only [Δ0,h₁,h₂,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  ring

lemma bond_norm (o : Plane) {a : ℝ} (ha : 0 < a) {i j : Site n} (h : step i j) :
    ‖location o a j - location o a i‖ = a := by
  rw [next_loc o a (i,j) (by simpa using h),add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos ha]
  have hh (x : Bool) : ‖axis x‖ = 1 := by
    cases x <;> simp [axis,Test.e₁,Test.e₂,Prod.norm_def]
  rw [hh,mul_one]

lemma wall_zero {i : Site n} (u : Heights n) (h : u i = 0)
    (hz : ∀ j, step i j ∨ step j i → u j = 0) : Δ0 u i = 0 := by
  rw [Δ0,sum_eq_zero,sum_eq_zero,add_zero]
  · intro j _; split
    next hl => rw [h,hz _ (Or.inr hl),sub_zero]
    · rfl
  · intro j _; split
    next hl => rw [h,hz _ (Or.inl hl),sub_zero]
    · rfl

def st (f : Test) (a : ℝ) (x : Plane) := 4*f.1 x - f.1 (x+(a,0)) - f.1 (x-(a,0))
    - f.1 (x+(0,a)) - f.1 (x-(0,a))

lemma Δ0_pick {q : Square} (f : Test) (hf : tsupport f.1 ⊆ q.inside) :
    ∀ᶠ N in atTop, ∀ i : Site (order q N),
      Δ0 (pick q.center (mesh N) f) i = st f (mesh N) (location q.center (mesh N) i) := by
  filter_upwards [wall_neighbourhood hf,eventually_gt_atTop 0] with N hn hN i
  let a := mesh N
  let o := q.center
  have ha : 0 < a := by unfold a mesh; positivity
  by_cases h : groundedEnds i = 0
  · obtain ⟨E,W,U,S,⟨hE,hE'⟩,⟨hW,hW'⟩,⟨hU,hU'⟩,⟨hS,hS'⟩,hl⟩ :=
      inside4 h (pick o a f)
    have he : location o a E = location o a i+(a,0) := by
      ext <;> simp [location,hE,hE']
      ring
    have hw : location o a W = location o a i-(a,0) := by
      ext <;> simp [location,← hW,hW']
      ring
    have hu : location o a U = location o a i+(0,a) := by
      ext <;> simp [location,hU,hU']
      ring
    have hs : location o a S = location o a i-(0,a) := by
      ext <;> simp [location,← hS,hS']
      ring
    change Δ0 (pick o a f) i = st f a (location o a i)
    simpa only [pick,he,hw,hu,hs,st] using hl
  obtain ⟨h₁,h₂⟩ := hn i h
  let z := location o a i
  have hm (v : Plane) (hv : ‖v‖ = a) : f.1 (z+v) = 0 ∧ f.1 (z-v) = 0 := by
    constructor <;> apply h₂ <;> change ‖_ - z‖ ≤ 2*a
    · rw [add_sub_cancel_left,hv]; linarith
    · rw [sub_right_comm,sub_self,zero_sub,norm_neg,hv]; linarith
  have he := hm (a,0) (by simp [Prod.norm_def,abs_of_pos ha,ha.le])
  have hu := hm (0,a) (by simp [Prod.norm_def,abs_of_pos ha,ha.le])
  have hz : Δ0 (pick o a f) i = 0 := by
    apply wall_zero _ h₁
    intro j hj
    have hb : ‖location o a j - z‖ = a := by
      rcases hj with hj|hj
      · exact bond_norm o ha hj
      · rw [norm_sub_rev]; exact bond_norm o ha hj
    apply h₂
    change ‖location o a j - z‖ ≤ 2*a
    linarith
  change Δ0 (pick o a f) i = st f a z
  change f.1 z=0 at h₁
  rw [hz,st,h₁,he.1,he.2,hu.1,hu.2]
  ring

end Debye.Grid
