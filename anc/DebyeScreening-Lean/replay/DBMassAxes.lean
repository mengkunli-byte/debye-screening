import DBMassLine

/-! Separation of the two reflecting axes and the mixed Hessian identity. -/
open Finset MeasureTheory
noncomputable section
namespace Debye.Mass
open Grid

variable {n : ℕ}

def turn (x : Heights n) : Heights n := fun p => x p.swap
def dX (x : Heights n) (e : Fin n × Fin n) (j : Fin n) := x (e.1,j)-x (e.2,j)
def ax (x : Heights n) (p : Site n) :=
  ∑ e ∈ steps n,
    ((if p.1=e.1 then dX x e p.2 else 0) - (if p.1=e.2 then dX x e p.2 else 0))
def ay (x : Heights n) := turn (ax (turn x))
def lap (x : Heights n) := ax x + ay x

def horiz (p : (Fin n × Fin n) × Fin n) : Site n × Site n :=
  ((p.1.1,p.2),(p.1.2,p.2))
def vert (p : (Fin n × Fin n) × Fin n) : Site n × Site n :=
  ((p.2,p.1.1),(p.2,p.1.2))

lemma sum_edges (f : Site n × Site n → ℝ) :
    (∑ e ∈ bonds n,f e) =
      (∑ e ∈ steps n,∑ j,f ((e.1,j),(e.2,j))) +
      (∑ e ∈ steps n,∑ j,f ((j,e.1),(j,e.2))) := by
  let s := steps n ×ˢ (univ : Finset (Fin n))
  have he : bonds n = s.image horiz ∪ s.image vert := by
    ext ⟨⟨a,b⟩,c,d⟩
    simp only [mem_bonds,step,mem_union,mem_image,Prod.exists,mem_product,s,mem_univ,
      and_true,steps,mem_filter,true_and,horiz,vert,Prod.mk.injEq,← Fin.ext_iff]
    grind
  have hd : Disjoint (s.image horiz) (s.image vert) := by
    simp only [disjoint_left,mem_image,Prod.exists,s,mem_product,steps,mem_filter,
      mem_univ,and_true,true_and,horiz,vert]
    grind
  have hh : Set.InjOn horiz (s : Set ((Fin n × Fin n) × Fin n)) := by
    intro p _ q _ e; simp [horiz] at e; grind
  have hv : Set.InjOn vert (s : Set ((Fin n × Fin n) × Fin n)) := by
    intro p _ q _ e; simp [vert] at e; grind
  rw [he,sum_union hd,sum_image hh,sum_image hv]
  simp only [s,sum_product,horiz,vert]

lemma ax_energy (x y : Heights n) :
    (∑ p, ax x p * y p) = ∑ e ∈ steps n, ∑ j, dX x e j * dX y e j := by
  simp only [ax,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte,dX]
  ring

lemma ay_energy (x y : Heights n) :
    (∑ p, ay x p * y p) = ∑ e ∈ steps n, ∑ j, dX (turn x) e j * dX (turn y) e j := by
  rw [←ax_energy,Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
  rfl

lemma polar_lap (x y : Heights n) (d A h : ℝ) :
    (box n d A h .N).polar x y =
      h*(∑ p,x p*y p) + stiffness d*(∑ p,lap x p*y p) := by
  simp only [RealBox.polar,box,reduceCtorEq,↓reduceIte,add_zero,lap,Pi.add_apply,add_mul,
    sum_add_distrib,ax_energy,ay_energy,sum_edges,turn,dX,Prod.swap]
  simp only [mul_assoc,←mul_sum,mul_add]

lemma ax_sq (x : Heights n) :
    (∑ p, ax x p * x p) = ∑ j, oneCost (fun i => x (i,j)) := by
  rw [ax_energy,sum_comm]
  simp only [oneCost,dX,sq]

lemma ay_sq (x : Heights n) :
    (∑ p, ay x p * x p) = ∑ j, oneCost (fun i => x (j,i)) := by
  rw [ay_energy,sum_comm]
  simp only [oneCost,dX,sq,turn,Prod.swap]

def mixed (x : Heights n) := ∑ e ∈ steps n, oneCost (dX x e)
lemma mixed_cost (x : Heights n) :
    (∑ p, ax x p * ay x p) = mixed x := by
  rw [ax_energy]
  refine sum_congr rfl fun e _ => ?_
  simp only [dX,ay,turn,ax,Prod.swap,oneCost,←sum_sub_distrib,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [mul_sub,mul_ite,mul_zero,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte]
  ring

lemma mixed_bound (x : Heights n) :
    2 * mixed x ≤ ∑ p,(lap x p)^2 := by
  rw [←mixed_cost,mul_sum]
  exact sum_le_sum fun p _ => by unfold lap; rw [Pi.add_apply]; nlinarith [sq_nonneg (ax x p),sq_nonneg (ay x p)]

end Debye.Mass
