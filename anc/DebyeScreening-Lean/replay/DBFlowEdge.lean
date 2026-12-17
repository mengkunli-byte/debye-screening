import DBFlowFlux
/-! # Square edges: summation by parts with a zero exterior layer -/
open Real Finset
noncomputable section
namespace Debye.Flow

section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
def push (f : I → J) (u : I → ℝ) (z : J) :=
  ∑ i, if z=f i then u i else 0
def slope (f g : I → J) (u : I → ℝ) (z : J) := push f u z - push g u z

lemma dual_push (V : J → ℝ) (f : I → J) (u : I → ℝ) :
    (∑ z, V z * push f u z) = ∑ i, V (f i) * u i := by
  simp only [push,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp

lemma dual_slope (V : J → ℝ) (f g : I → J) (u : I → ℝ) :
    (∑ z, V z * slope f g u z) = ∑ i, (V (f i)-V (g i)) * u i := by
  simp only [slope,mul_sub,sub_mul,sum_sub_distrib,dual_push]

omit [Fintype J] in
lemma push_home {f : I → J} (hf : Function.Injective f) (u : I → ℝ) (i : I) :
    push f u (f i) = u i := by
  classical
  simp [push,hf.eq_iff]

lemma diagonal {f : I → J} (hf : Function.Injective f) (u : I → ℝ) :
    (∑ z, (push f u z)^2) = ∑ i, (u i)^2 := by
  simp only [sq,dual_push,push_home hf]

lemma cross (f g : I → J) (u v : I → ℝ) :
    (∑ z, push f u z * push g v z) =
      ∑ i, ∑ j, if f i = g j then u i * v j else 0 := by
  rw [dual_push,sum_comm]
  simp [push,sum_mul,ite_mul,eq_comm]

def exposed {I J : Type*} (g : I → J) (z : J) : ℝ := by
  classical
  exact if ∃ i, g i=z then 0 else 1

omit [Fintype J] in
lemma exposed_cost {g : I → J} (hg : Function.Injective g) (z : J) (a : ℝ) :
    (∑ j, if z=g j then a else 0) = a - exposed g z * a := by
  classical
  by_cases h : ∃ j, g j=z
  · rw [exposed,ite_eq_left h]
    obtain ⟨j,rfl⟩ := h
    simp [hg.eq_iff]
  · rw [exposed,ite_eq_right h]
    push Not at h
    simp [fun j => (h j).symm]

omit [Fintype J] in
lemma forward {g : I → J} (hg : Function.Injective g) (f : I → J) (u : I → ℝ) :
    (∑ i, ∑ j, if f i=g j then (u i)^2 else 0) =
      (∑ i, (u i)^2) - ∑ i, exposed g (f i)*(u i)^2 := by
  simp only [exposed_cost hg,sum_sub_distrib]

omit [Fintype J] in
lemma backward {f : I → J} (hf : Function.Injective f) (g : I → J) (u : I → ℝ) :
    (∑ i, ∑ j, if f i=g j then (u j)^2 else 0) =
      (∑ j, (u j)^2) - ∑ j, exposed f (g j)*(u j)^2 := by
  rw [sum_comm]
  simpa only [eq_comm] using forward hf g u

lemma slope_energy {f g : I → J} (hf : Function.Injective f)
    (hg : Function.Injective g) (u : I → ℝ) :
    (∑ z, (slope f g u z)^2) =
      (∑ i, ∑ j, if f i=g j then (u i-u j)^2 else 0) +
       ∑ i, (exposed g (f i) + exposed f (g i))*(u i)^2 := by
  have h (i j : I) : (if f i=g j then (u i-u j)^2 else 0) =
      (if f i=g j then (u i)^2 else 0) + (if f i=g j then (u j)^2 else 0) -
      2*(if f i=g j then u i*u j else 0) := by split <;> ring
  simp only [h]
  simp only [slope,show ∀ a b : ℝ, (a-b)^2 = a^2+b^2-2*(a*b) from fun a b => by ring,
    sum_add_distrib,sum_sub_distrib,← mul_sum,diagonal hf,diagonal hg,forward hg,
    backward hf,cross,add_mul]
  ring

end
open Grid Shell
variable {n : ℕ}

def shift (y : Site n) : Site (n+1) := (y.1.succ,y.2.succ)
def west (y : Site n) : Site (n+1) := (y.1.castSucc,y.2.succ)
def south (y : Site n) : Site (n+1) := (y.1.succ,y.2.castSucc)

lemma shift_inj : Function.Injective (@shift n) := by
  intro i j; simp [shift,Prod.ext_iff]
lemma west_inj : Function.Injective (@west n) := by
  intro i j; simp [west,Prod.ext_iff]
lemma south_inj : Function.Injective (@south n) := by
  intro i j; simp [south,Prod.ext_iff]

lemma is_west (i j : Site n) :
    shift i = west j ↔ i.1.val+1 = j.1.val ∧ i.2.val=j.2.val := by
  simp [shift,west,Prod.ext_iff,Fin.ext_iff]
lemma is_south (i j : Site n) :
    shift i = south j ↔ i.1.val = j.1.val ∧ i.2.val+1=j.2.val := by
  simp [shift,south,Prod.ext_iff,Fin.ext_iff]

lemma end_price (i : Site n) :
    (exposed west (shift i) + exposed shift (west i)) +
    (exposed south (shift i) + exposed shift (south i)) =
    (groundedEnds i : ℝ) := by
  have hr : (∃ j, west j=shift i) ↔ i.1.val+1 ≠ n := by
    constructor
    · rintro ⟨j,h⟩
      obtain ⟨h,_⟩ := (is_west _ _).mp h.symm
      omega
    · intro h
      refine ⟨(⟨i.1.val+1,by omega⟩,i.2),((is_west _ _).mpr ?_).symm⟩
      exact ⟨rfl,rfl⟩
  have hl : (∃ j, shift j=west i) ↔ i.1.val ≠ 0 := by
    constructor
    · rintro ⟨j,h⟩
      obtain ⟨h,_⟩ := (is_west _ _).mp h
      omega
    · intro h
      exact ⟨(⟨i.1.val-1,by omega⟩,i.2),
        (is_west _ _).mpr ⟨Nat.sub_add_cancel (by omega),rfl⟩⟩
  have hu : (∃ j, south j=shift i) ↔ i.2.val+1 ≠ n := by
    constructor
    · rintro ⟨j,h⟩
      obtain ⟨_,h⟩ := (is_south _ _).mp h.symm
      omega
    · intro h
      refine ⟨(i.1,⟨i.2.val+1,by omega⟩),((is_south _ _).mpr ?_).symm⟩
      exact ⟨rfl,rfl⟩
  have hd : (∃ j, shift j=south i) ↔ i.2.val ≠ 0 := by
    constructor
    · rintro ⟨j,h⟩
      obtain ⟨_,h⟩ := (is_south _ _).mp h
      omega
    · intro h
      exact ⟨(i.1,⟨i.2.val-1,by omega⟩),(is_south _ _).mpr ⟨rfl,Nat.sub_add_cancel (by omega)⟩⟩
  simp only [exposed, hr,hl,hu,hd, ne_eq,ite_not,groundedEnds,Nat.cast_add,
    Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  ring

lemma edge_price (u : Heights n) :
    (∑ i, ∑ j, if shift i = west j then (u i-u j)^2 else 0) +
    (∑ i, ∑ j, if shift i = south j then (u i-u j)^2 else 0) = grad u := by
  conv_rhs => rw [grad,bonds,sum_filter,Fintype.sum_prod_type]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hh : shift i = west j
  · have hn : shift i ≠ south j := by
      intro h
      have := ((is_west _ _).mp hh).1
      have := ((is_south _ _).mp h).1
      omega
    have hs : step i j := Or.inl ((is_west _ _).mp hh)
    rw [ite_eq_left hh,ite_eq_right hn,ite_eq_left hs,add_zero]
    rfl
  · by_cases hv : shift i = south j
    · have hs : step i j := Or.inr ((is_south _ _).mp hv)
      rw [ite_eq_right hh,ite_eq_left hv,ite_eq_left hs,zero_add]
      rfl
    · have hs : ¬step i j := fun h => h.elim (fun a => hh ((is_west _ _).mpr a))
        (fun a => hv ((is_south _ _).mpr a))
      rw [ite_eq_right hh,ite_eq_right hv,ite_eq_right hs,zero_add]

def dX (u : Heights n) := slope shift west u
def dY (u : Heights n) := slope shift south u

theorem energy (d A : ℝ) (u : Heights n) :
    (box n d A 0 .D).q u =
      stiffness d * (∑ z, ((dX u z)^2 + (dY u z)^2)) := by
  rw [sum_add_distrib,dX,dY,slope_energy shift_inj west_inj,
    slope_energy shift_inj south_inj,add_add_add_comm,edge_price,
    ← sum_add_distrib,RealBox.q]
  have hd (i : Site n) :
      (exposed west (shift i) + exposed shift (west i))*(u i)^2 +
      (exposed south (shift i) + exposed shift (south i))*(u i)^2 =
      (groundedEnds i : ℝ)*(u i)^2 := by rw [← add_mul,end_price]
  simp only [hd,box,ite_true,zero_add,grad,diffCost,mul_add,mul_sum,mul_assoc]
  exact add_comm _ _

lemma point_flux (x i : Site n) :
    (horiz (shift x) (shift i)-horiz (shift x) (west i)) +
    (vert (shift x) (shift i)-vert (shift x) (south i)) =
    if i=x then 2*π else 0 := by
  have h := flux_div_grid x.1.val x.2.val i.1.val i.2.val
  simp only [horiz,vert,shift,west,south,Prod.ext_iff,Fin.ext_iff,Fin.val_succ,
    Fin.val_castSucc,Nat.cast_add,Nat.cast_one,add_sub_add_right_eq_sub]
  simp only [← sub_sub]
  exact h

theorem divergence (x : Site n) (u : Heights n) :
    (∑ z, (horiz (shift x) z * dX u z + vert (shift x) z * dY u z)) =
      2*π*u x := by
  rw [sum_add_distrib,dX,dY,dual_slope,dual_slope,← sum_add_distrib]
  simp only [← add_mul,point_flux,ite_mul,zero_mul]
  simp

end Debye.Flow
