import DBBlockPoincare
open Finset
noncomputable section
namespace Debye.Grid
open Shell

/-- A square of side k contained in the physical n-by-n lattice. -/
structure SquareBlock (n k : ℕ) where
  lo : ℕ × ℕ
  xh : lo.1 + k ≤ n
  yh : lo.2 + k ≤ n

namespace SquareBlock
variable {n k l : ℕ} (P : SquareBlock n k) (Q : SquareBlock n l)

include P in
lemma le : k ≤ n := (Nat.le_add_left _ _).trans P.xh

def put : Site k ↪ Site n where
  toFun i := (⟨P.lo.1+i.1.val,by have := P.xh; omega⟩,
    ⟨P.lo.2+i.2.val,by have := P.yh; omega⟩)
  inj' := by
    intro i j h
    have h1 := congrArg (fun x : Site n => x.1.val) h
    have h2 := congrArg (fun x : Site n => x.2.val) h
    exact Prod.ext (Fin.ext (Nat.add_left_cancel h1)) (Fin.ext (Nat.add_left_cancel h2))

def points : Finset (Site n) := univ.map P.put

lemma count : P.points.card = k^2 := by simp [points,sq]

lemma inside (i : Site n) : i ∈ P.points ↔
    P.lo.1 ≤ i.1.val ∧ i.1.val < P.lo.1+k ∧
    P.lo.2 ≤ i.2.val ∧ i.2.val < P.lo.2+k := by
  rw [points,mem_map]
  constructor
  · rintro ⟨j,_,rfl⟩
    change P.lo.1 ≤ P.lo.1+j.1.val ∧ P.lo.1+j.1.val < P.lo.1+k ∧
      P.lo.2 ≤ P.lo.2+j.2.val ∧ P.lo.2+j.2.val < P.lo.2+k
    omega
  rintro ⟨h1,h2,h3,h4⟩
  refine ⟨(⟨i.1.val-P.lo.1,by omega⟩,⟨i.2.val-P.lo.2,by omega⟩),mem_univ _,?_⟩
  exact Prod.ext (Fin.ext (Nat.add_sub_of_le h1)) (Fin.ext (Nat.add_sub_of_le h3))

def enlarge (h : l ≤ n) : SquareBlock n l :=
  ⟨(min P.lo.1 (n-l),min P.lo.2 (n-l)),by dsimp; omega,by dsimp; omega⟩

lemma enlarge_sub (h : l ≤ n) (hl : k ≤ l) :
    P.points ⊆ (P.enlarge h).points := by
  intro i hi
  rw [inside] at hi ⊢
  simp only [enlarge]
  have := P.xh
  have := P.yh
  omega

lemma grad_le (x : Heights n) : grad (x ∘ P.put) ≤ grad x := by
  apply cost_inj (t:=bonds k) x (fun e => (P.put e.1,P.put e.2))
  · rintro e he
    rw [mem_bonds,step] at he ⊢
    have h1 (i : Site k) : (P.put i).1.val = P.lo.1 + i.1.val := rfl
    have h2 (i : Site k) : (P.put i).2.val = P.lo.2 + i.2.val := rfl
    simp only [h1,h2]
    omega
  intro e _ f _ h
  exact Prod.ext (P.put.injective (congrArg Prod.fst h))
    (P.put.injective (congrArg Prod.snd h))

def vec (i : Site n) : ℝ := if i ∈ P.points then ((k:ℝ)^2)⁻¹ else 0

lemma vec_nonneg : 0 ≤ P.vec := by intro i; unfold vec; split <;> positivity

lemma sum_vec (hk : 0 < k) : (∑ i,P.vec i) = 1 := by
  have hs : univ.filter (fun i => i ∈ P.points) = P.points := by ext; simp
  simp only [vec,← sum_filter,hs,sum_const,nsmul_eq_mul,count,Nat.cast_pow]
  field_simp

lemma norm_vec : (∑ i,(P.vec i)^2) = ((k:ℝ)^2)⁻¹ := by
  have hs : univ.filter (fun i => i ∈ P.points) = P.points := by ext; simp
  simp only [vec,ite_pow,zero_pow (by decide : (2:ℕ) ≠ 0),← sum_filter,hs,
    sum_const,nsmul_eq_mul,count,Nat.cast_pow]
  by_cases h : k = 0
  · simp [h]
  field_simp

lemma norm_diff (hk : 0 < k) (hl : k ≤ l) :
    (∑ i,((P.vec-Q.vec) i)^2) ≤ 4 / (k:ℝ)^2 := by
  calc
    _ ≤ ∑ i,2*(P.vec i)^2 + ∑ i,2*(Q.vec i)^2 := by
      rw [←sum_add_distrib]
      exact sum_le_sum fun i _ => by
        rw [Pi.sub_apply]
        nlinarith [sq_nonneg (P.vec i + Q.vec i)]
    _ ≤ _ := by
      rw [←mul_sum,←mul_sum,P.norm_vec,Q.norm_vec]
      have ht := inv_anti₀ (show 0 < (k:ℝ)^2 by positivity)
        (show (k:ℝ)^2 ≤ (l:ℝ)^2 by gcongr)
      rw [div_eq_mul_inv]
      linarith only [ht]

lemma restrict_sum (f : Heights n) (hf : ∀ i, i ∉ P.points → f i = 0) :
    (∑ i, f (P.put i)) = ∑ i, f i := by
  rw [←sum_map]
  exact sum_subset (subset_univ P.points) (fun i _ h => hf i h)

lemma neutral_energy (f : Heights n) (x : Heights n) (hk : 0 < k)
    (hf : ∀ i, i ∉ P.points → f i = 0) (hs : ∑ i, f i = 0) :
    fieldSum f x ^ 2 ≤ 4 * (k:ℝ)^2 * (∑ i,f i^2) * grad x := by
  have ht := neutral_bound hk (f ∘ P.put) ((P.restrict_sum f hf).trans hs) (x ∘ P.put)
  have hm := P.restrict_sum (fun i => f i*x i) (fun i hi => by simp [hf i hi])
  have hn := P.restrict_sum (fun i => f i^2) (fun i hi => by simp [hf i hi])
  simp only [fieldSum,Function.comp_apply] at ht
  rw [hm,hn] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (P.grad_le x) (by positivity))

lemma compare (x : Heights n) (hk : 0 < k) (hl : k ≤ l)
    (hs : P.points ⊆ Q.points) (ht : l ≤ 16 * k) :
    fieldSum (P.vec - Q.vec) x ^ 2 ≤ 4096 * grad x := by
  have hf (i : Site n) (hi : i ∉ Q.points) : (P.vec-Q.vec) i = 0 := by
    simp [vec,hi,mt (@hs i) hi]
  have he : ∑ i,(P.vec-Q.vec) i = 0 := by
    simp only [Pi.sub_apply,sum_sub_distrib,P.sum_vec hk,Q.sum_vec (hk.trans_le hl),sub_self]
  apply (Q.neutral_energy _ x (hk.trans_le hl) hf he).trans
  apply mul_le_mul_of_nonneg_right _ (grad_nonneg _)
  have hl' : (l:ℝ) ≤ 16 * k := by exact_mod_cast ht
  calc
    _ ≤ 4*(16*(k:ℝ))^2 * (4/(k:ℝ)^2) := by gcongr; exact P.norm_diff Q hk hl
    _ = _ := by field_simp; ring

end SquareBlock
end Debye.Grid
