import DBRatioBarrier
import DBGibbsGreen

/-! The stiffness form as the ordinary four-neighbour Laplacian,
including corners and the one-vertex box. -/
open Finset
noncomputable section
namespace Debye.Grid.Poisson

variable {n : ℕ}

def node (i : Site n) : Point := (i.1.val,i.2.val)

lemma node_inj : Function.Injective (@node n) := by
  intro i j h
  simp only [node,Prod.ext_iff,Nat.cast_inj] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

def zeroExt (x : Heights n) (p : Point) := ∑ i,if p = node i then x i else 0

@[simp] lemma zeroExt_node (x : Heights n) (i : Site n) : zeroExt x (node i) = x i := by
  simp [zeroExt,node_inj.eq_iff]

lemma zeroExt_out (x : Heights n) (p : Point) (h : ∀ i : Site n,p ≠ node i) :
    zeroExt x p = 0 := by simp [zeroExt,h]

lemma adjacent_pair (i j : Site n) (a : ℝ) :
    four (fun p => if p=node j then a else 0) (node i) =
    (if step i j then a else 0) + if step j i then a else 0 := by
  simp only [four,node,Prod.ext_iff,step]
  have f (u v : ℕ) : (u:ℤ)+1=v ↔ u+1=v := by omega
  have b (u v : ℕ) : (u:ℤ)-1=v ↔ v+1=u := by omega
  simp only [f,b,Nat.cast_inj]
  have key (b c : Prop) [Decidable b] [Decidable c] (h : b → c → False) :
      (if b ∨ c then a else 0) = (if b then a else 0) + (if c then a else 0) := by
    by_cases h1 : b
    · simp [h1,show ¬ c from h h1]
    simp [h1]
  rw [key _ _ (by omega),key _ _ (by omega)]
  simp only [show j.1.val = i.1.val ↔ i.1.val = j.1.val from eq_comm,
    show j.2.val = i.2.val ↔ i.2.val = j.2.val from eq_comm]
  ring

lemma four_sum (x : Heights n) (i : Site n) :
    four (zeroExt x) (node i) =
    (∑ j, if step i j then x j else 0) + (∑ j,if step j i then x j else 0) := by
  rw [← sum_add_distrib]
  simp_rw [← adjacent_pair]
  simp only [four,zeroExt,sum_add_distrib]

lemma boundary (i : Site n) :
    four (zeroExt (fun _ : Site n => 1)) (node i) + (groundedEnds i:ℝ) = 4 := by
  have e (u v : ℤ) : zeroExt (fun _ : Site n => 1) (u,v) =
      if 0 ≤ u ∧ u < n ∧ 0 ≤ v ∧ v < n then 1 else 0 := by
    split
    · have hu : u = (u.toNat:ℤ) := by omega
      have hv : v = (v.toNat:ℤ) := by omega
      exact (congrArg (zeroExt (fun _ : Site n => 1))
        (show (u,v)=node (n:=n) (⟨u.toNat,by omega⟩,⟨v.toNat,by omega⟩) from
           Prod.ext hu hv)).trans (zeroExt_node _ _)
    · apply zeroExt_out
      intro j he
      have he' := (Prod.ext_iff.mp he)
      simp only [node] at he'
      omega
  simp only [four,node,e,groundedEnds,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  have h1 : ((i.1.val:ℤ)+1<n) ↔ i.1.val+1 ≠ n := by omega
  have h2 : 0 ≤ (i.1.val:ℤ)-1 ↔ i.1.val ≠ 0 := by omega
  have h3 : ((i.2.val:ℤ)+1<n) ↔ i.2.val+1 ≠ n := by omega
  have h4 : 0 ≤ (i.2.val:ℤ)-1 ↔ i.2.val ≠ 0 := by omega
  simp only [h1,h2,h3,h4,show 0 ≤ (i.1.val:ℤ)+1 by omega,show 0 ≤ (i.2.val:ℤ)+1 by omega,
    show (i.1.val:ℤ) < n by omega,show (i.2.val:ℤ) < n by omega,
    show (i.1.val:ℤ)-1 < n by omega,show (i.2.val:ℤ)-1 < n by omega,
    Nat.cast_nonneg,and_true,true_and,ne_eq,ite_not]
  split_ifs <;> norm_num

def lap (f : Point → ℝ) (i : Point) := 4*f i - four f i

lemma polar_lap (d A : ℝ) (x y : Heights n) :
    (box n d A 0 .D).polar x y =
      stiffness d * ∑ i,lap (zeroExt x) (node i) * y i := by
  have he (i j : Site n) :
      (if step i j then stiffness d * (x i-x j) * (y i-y j) else 0) =
        stiffness d * ((if step i j then 1 else 0)*x i -
          (if step i j then x j else 0)) * y i +
        stiffness d * ((if step i j then 1 else 0)*x j -
          (if step i j then x i else 0)) * y j := by
    split <;> ring
  simp only [RealBox.polar,box,ite_true,zero_add,bonds,sum_filter]
  conv_lhs => rhs; rw [Fintype.sum_prod_type]
  simp only [he]
  simp only [sum_add_distrib]
  conv_lhs => rhs; rhs; rw [sum_comm]
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [← sum_mul,← mul_sum,sum_sub_distrib,lap,zeroExt_node,four_sum]
  have hu := boundary i
  rw [four_sum] at hu
  linear_combination (stiffness d * x i * y i) * hu

end Debye.Grid.Poisson
