import DBFreePatch
import DBFlowEdge
import DBGridChi

/-! Real Dirichlet data are controlled by neutral free sources.  Plant
the test in a larger box and its negative in a disjoint translate;
the latter is zero on the lifted Dirichlet configuration. -/

open MeasureTheory Finset Filter
noncomputable section
namespace Debye.Grid
open Flow
variable {n m : ℕ}

lemma edge_price {J : Type} [DecidableEq J] [Fintype J] {f g : Site n → J}
    (hf : Function.Injective f) (hg : Function.Injective g) (x : Heights n) :
    (∑ j, (Flow.slope f g x j)^2) =
      2 * ∑ i, (x i)^2 -
      2 * ∑ i, ∑ j, if f i = g j then x i * x j else 0 := by
  simp only [Flow.slope,show ∀ a b : ℝ, (a-b)^2 = a^2+b^2-2*(a*b) from fun a b => by ring,
    sum_add_distrib,sum_sub_distrib,← mul_sum,diagonal hf,diagonal hg,cross]
  ring

lemma eq_sum_emb {I J : Type} [Fintype I] [Fintype J] (e : I ↪ J)
    (f : J → ℝ) (h : ∀ j, j ∉ Set.range e → f j = 0) :
    (∑ j, f j) = ∑ i, f (e i) := by
  classical
  rw [Order.split e]
  exact add_eq_left.mpr (sum_eq_zero fun i hi => h i (mem_filter.mp hi).2)

lemma ext_pair (e : Site n ↪ Site m) (x : Heights n) (A : Site m → Site m → Prop)
    [DecidableRel A] :
    (∑ i, ∑ j, if A i j then Order.ext e x i * Order.ext e x j else 0)
    = ∑ i, ∑ j, if A (e i) (e j) then x i * x j else 0 := by
  rw [eq_sum_emb e _ (by intros i hi; simp [Order.ext_out e x i hi])]
  refine sum_congr rfl fun i _ => ?_
  rw [eq_sum_emb e _ (fun j hj => by simp [Order.ext_out e x j hj])]
  simp [Order.ext_in]

def corner (h : 2*n+1 ≤ m) : Site n ↪ Site m where
  toFun i := (⟨i.1.val,by omega⟩,⟨i.2.val,by omega⟩)
  inj' := by intro i j h; simp [Prod.ext_iff,Fin.ext_iff] at h ⊢; exact h

def across (h : 2*n+1 ≤ m) : Site n ↪ Site m where
  toFun i := (⟨i.1.val+n,by omega⟩,⟨i.2.val,by omega⟩)
  inj' := by intro i j h; simp [Prod.ext_iff,Fin.ext_iff] at h ⊢; exact h

lemma dir_lift (d A : ℝ) (h : 2*n+1 ≤ m) (x : Heights n) :
    (box m d 0 0 .D).q (Order.ext (corner h) x) = (box n d A 0 .D).q x := by
  rw [Flow.energy,Flow.energy,sum_add_distrib,sum_add_distrib]
  simp only [dX,dY,edge_price shift_inj west_inj,edge_price shift_inj south_inj,
    Order.ext_sq,ext_pair]
  simp only [is_west,is_south]
  rfl

def endSite (h : 2*n+1 ≤ m) : Site m := (⟨2*n,h⟩,⟨0,by omega⟩)

lemma anchor_lift (d A : ℝ) (hd : 0 < d) (h : 2*n+1 ≤ m) (x : Heights n) :
    (anchor (endSite h) d).q (Order.ext (corner h) x) ≤ (box n d A 0 .D).q x := by
  have he : endSite h ∉ Set.range (corner h) := by
    rintro ⟨i,hi⟩
    have : i.1.val = 2*n := congrArg (fun y => y.1.val) hi
    omega
  rw [anchor_q,Order.ext_out _ _ _ he,zero_pow (by decide : 2 ≠ 0),add_zero,←dir_lift d A h]
  simp only [RealBox.q,box]
  refine add_le_add_left ?_ _
  refine sum_le_sum fun i _ => ?_
  simp only [ite_true,show ¬ Wall.N = Wall.D by decide,ite_false,add_zero,zero_add,zero_mul]
  unfold stiffness
  positivity

def doubleTest (h : 2*n+1 ≤ m) (x : Heights n) :=
  Order.ext (corner h) x - Order.ext (across h) x

lemma disj (h : 2*n+1 ≤ m) (i : Site n) : corner h i ∉ Set.range (across h) := by
  rintro ⟨j,hj⟩
  have : j.1.val + n = i.1.val := congrArg (fun y => y.1.val) hj
  omega

lemma doubleTest_home (h : 2*n+1 ≤ m) (x : Heights n) :
    doubleTest h x ∘ corner h = x := by
  ext i; simp [doubleTest, Order.ext_in, Order.ext_out (across h) x _ (disj h i)]

lemma doubleTest_sum (h : 2*n+1 ≤ m) (x : Heights n) :
    (∑ i, doubleTest h x i) = 0 := by
  simp [doubleTest, sum_sub_distrib, Order.ext_total]

lemma doubleTest_sq (h : 2*n+1 ≤ m) (x : Heights n) :
    (∑ i, doubleTest h x i ^ 2) = 2 * ∑ i, (x i)^2 := by
  have he (i : Site n) : Order.ext (across h) x (corner h i) = 0 :=
    Order.ext_out _ _ _ (disj h i)
  simp only [doubleTest,Pi.sub_apply,
    show ∀ a b : ℝ, (a-b)^2 = a^2+b^2-2*(a*b) from fun a b => by ring,
    sum_add_distrib,sum_sub_distrib,Order.ext_sq,Order.ext_sum,he,
    mul_zero,sum_const_zero,zero_add,sub_zero,two_mul]

theorem pad_to_free (h : 2*n+1 ≤ m) (u : Heights n) {d A : ℝ}
    (hd : 0 < d) (ha : 0 ≤ A) :
    (∫ x, (fieldSum u x)^2 ∂(box n d A 0 .D).law) ≤
    ∫ x, (fieldSum (doubleTest h u) x)^2 ∂freeLaw (endSite h) d A := by
  have hb := grounded n d A 0 .D hd le_rfl (Or.inl rfl)
  simpa only [doubleTest_home] using
    free_of_patch _ hb (endSite h) hd A ha (fun _ => le_rfl) (corner h)
      (anchor_lift d A hd h) (doubleTest h u) (doubleTest_sum h u)

/-- An integer-sided family is sufficient. No relation between mesh and
physical side length beyond the uniform minimum mesh required. -/
def WholeChi (d z bK C : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ᶠ R : ℕ in atTop, ∀ p : Site (R*N), ∀ u : Heights (R*N),
    (∑ i, u i) = 0 →
    (∫ x, (fieldSum u x)^2 ∂freeLaw p d (act d z bK (mesh N))) ≤
       C * (N:ℝ)^2 * ∑ i, (u i)^2

theorem WholeChi.to_dir {d z bK C : ℝ} (hc : WholeChi d z bK C)
    (hd : 0 < d) (hz : 0 ≤ z) : GridChi d z bK (2*C) := by
  apply Eventually.of_forall
  intro q
  filter_upwards [hc,eventually_gt_atTop (0:ℕ)] with N hN hNp
  intro u
  obtain ⟨R,hR,hr⟩ := (hN.and (eventually_ge_atTop (2*order q N+1))).exists
  have hi := hr.trans (Nat.le_mul_of_pos_right _ hNp)
  have ha : 0 ≤ act d z bK (mesh N) := by unfold act mesh amplitude; positivity
  have hh := (pad_to_free hi u hd ha).trans (hR _ _ (doubleTest_sum hi u))
  rw [doubleTest_sq] at hh
  simp only [fieldSum] at hh
  simp_rw [mul_comm (u _)] at hh
  exact hh.trans_eq (by ring)

theorem NeutralChi.to_whole {d z bK C : ℝ} (hc : NeutralChi d z bK C) :
    WholeChi d z bK C := by
  filter_upwards [hc] with N hN
  filter_upwards [eventually_gt_atTop (0:ℕ)] with R hR
  exact hN _ (Nat.le_mul_of_pos_left _ hR)

end Debye.Grid

