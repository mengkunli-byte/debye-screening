import DBLocalize
open Finset
noncomputable section
namespace Debye.Grid
open Shell
variable {n m r : ℕ}

lemma hardy_step (u v d:ℝ) (hd : 1≤d) :
    u^2/(d+1)^2 + 2*u^2/(d+1) ≤ 8*(u-v)^2 + 2*v^2/d := by
  have h : 0<d := by linarith
  have h₁ : u^2/(d*(d+1)) + 2*u^2/(d+1) ≤ 8*(u-v)^2 + 2*v^2/d := by
    field_simp
    nlinarith only [sq_nonneg (u-2*(d+1)*(u-v)),
      mul_nonneg (show 0 ≤ (4*d-2)*(d+1) from
        mul_nonneg (by linarith) (by linarith)) (sq_nonneg (u-v))]
  refine le_trans (add_le_add_left ?_ _) h₁
  gcongr
  nlinarith

def toward (a j:Fin n) : Fin n :=
  ⟨if a.val<j.val then j.val-1 else if j.val<a.val then j.val+1 else j.val, by split_ifs <;> omega⟩

lemma toward_dist (a j:Fin n) (h:j≠a) :
    Nat.dist j.val a.val = Nat.dist (toward a j).val a.val + 1 := by
  simp only [toward,Nat.dist]
  split_ifs <;> omega

lemma toward_inj (a i j:Fin n) (hi:toward a i≠a) (hj:toward a j≠a)
    (h:toward a i=toward a j) : i=j := by
  simp only [ne_eq, Fin.ext_iff,toward] at *
  split_ifs at * <;> try simp only [Fin.val_mk] at *
  all_goals omega

def axisEdge (a:Fin n) (q:Fin n → Fin n → Site n) (j:Site n) :=
   (q (min j.1 (toward a j.1)) j.2,q (max j.1 (toward a j.1)) j.2)

lemma val_min_ax (x y:Fin n) : (min x y).val = min x.val y.val := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,min_eq_left (Fin.le_def.mp h)]
  · rw [min_eq_right h,min_eq_right (Fin.le_def.mp h)]
lemma val_max_ax (x y:Fin n) : (max x y).val = max x.val y.val := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (Fin.le_def.mp h)]
  · rw [max_eq_left h,max_eq_left (Fin.le_def.mp h)]

lemma axis_cost (a:Fin n) (q:Fin n → Fin n → Site n)
    (hq:∀i j k l, q i j = q k l → i=k ∧ j=l)
    (hx:∀i j k:Fin n, i.val+1=j.val → step (q i k) (q j k))
    (x:Heights n) :
   (∑ i ∈ univ.filter (fun i:Site n => i.1≠a), diffCost x (axisEdge a q i)) ≤ grad x := by
  refine cost_inj x (axisEdge a q) ?_ ?_
  · intro i hi
    have hh := (mem_filter.mp hi).2
    apply (mem_bonds _).mpr
    apply hx
    simp only [val_min_ax,val_max_ax,toward]
    split_ifs <;> omega
  · intro i hi j hj h
    have e1 := hq _ _ _ _ (congrArg Prod.fst h)
    have e2 := hq _ _ _ _ (congrArg Prod.snd h)
    refine Prod.ext ?_ e1.2
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    have h1 := congrArg Fin.val e1.1
    have h2 := congrArg Fin.val e2.1
    simp only [val_min_ax, val_max_ax,toward] at h1 h2
    split_ifs at h1 h2 <;> try simp only [Fin.val_mk] at h1 h2
    all_goals omega

lemma hardy_axis (a:Fin n) (q:Fin n → Fin n → Site n)
    (hq:∀i j k l, q i j = q k l → i=k ∧ j=l)
    (hx:∀i j k:Fin n, i.val+1=j.val → step (q i k) (q j k))
    (x:Heights n) :
   (∑ j:Site n, (x (q j.1 j.2)-x (q a j.2))^2/((Nat.dist j.1.val a.val:ℝ)+1)^2)
     ≤ 8*grad x := by
  let g (j:Site n) := x (q j.1 j.2)-x (q a j.2)
  let d (j:Site n) : ℝ := Nat.dist j.1.val a.val
  let P (j:Site n) : Site n := (toward a j.1,j.2)
  let E (j:Site n) := 2*(g j)^2/(d j+1)
  let t := univ.filter (fun j:Site n => j.1≠a)
  have hs (j) (hj:j∈t) : g j^2/(d j+1)^2 + E j ≤
      8*diffCost x (axisEdge a q j) + E (P j) := by
    have h := (mem_filter.mp hj).2
    have h1 : d j = d (P j)+1 := by
      simp only [d,P,toward_dist a j.1 h,Nat.cast_add,Nat.cast_one]
    have h2 : (g j-g (P j))^2=diffCost x (axisEdge a q j) := by
      simp only [g,P,axisEdge,diffCost]
      rcases le_total j.1 (toward a j.1) with k|k
      · rw [min_eq_left k,max_eq_right k]; ring
      · rw [min_eq_right k,max_eq_left k]; ring
    have hh := hardy_step (g j) (g (P j)) (d j) (by rw [h1]; simp [d])
    rw [h2] at hh
    unfold E
    rw [←h1]
    exact hh
  have he : (∑ j∈t,E (P j))≤∑ j∈t,E j := by
    let s := t.filter (fun j=>(P j).1≠a)
    have hi : Set.InjOn P ↑s := by
      intro i hi j hj h
      exact Prod.ext (toward_inj _ _ _ (mem_filter.mp hi).2
        (mem_filter.mp hj).2 (congrArg Prod.fst h)) (show (P i).2=(P j).2 from congrArg Prod.snd h)
    rw [←sum_subset (s₁:=s) (s₂:=t) (filter_subset _ t) (f:=fun j=>E (P j)) ?_]
    · rw [←sum_image hi]
      refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun j hj =>
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩) ?_
      intro j _ _
      unfold E d
      positivity
    · intro j hj h
      have hb : (P j).1=a := by by_contra hk; exact h (mem_filter.mpr ⟨hj,hk⟩)
      simp [E,g,hb]
  have hs' := sum_le_sum hs
  rw [sum_add_distrib,sum_add_distrib,←mul_sum] at hs'
  change (∑ j,g j^2/(d j+1)^2)≤_
  rw [←sum_subset (s₁:=t) (s₂:=univ) (subset_univ t) (f:=fun j=>g j^2/(d j+1)^2) ?_]
  · have ha : (∑ j∈t,diffCost x (axisEdge a q j))≤grad x :=
      axis_cost a q hq hx x
    linarith
  · intro j hj h
    have hb : j.1=a := by by_contra hk; exact h (mem_filter.mpr ⟨hj,hk⟩)
    simp [g,hb]

end Debye.Grid

