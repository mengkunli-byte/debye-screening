import DBWindow
open Finset
noncomputable section
namespace Debye.Grid
open Shell
variable {n m r : ℕ}


def tent (r s:ℕ) := min r (2*r-s)
def centreMean (i:Site n) (r:ℕ) (x:Heights n) := fullMean (window i (2*r) x)

def localize (i:Site n) (r:ℕ) (x:Heights n) (j:Site n) : ℝ :=
  ((tent r (shellIdx i j)):ℝ) * (x j - centreMean i r x) / r

lemma localize_core {i j:Site n} (hr : 0<r) (hj:shellIdx i j ≤ r) (x:Heights n) :
    localize i r x j = x j - centreMean i r x := by
  have he : tent r (shellIdx i j) = r := by unfold tent; omega
  rw [localize,he,mul_div_cancel_left₀ _ (by positivity)]

lemma edge_tent {s t:ℕ} (h:s≤t+1 ∧ t≤s+1) (x y a:ℝ) :
    ((tent r s : ℝ)*(x-a)-(tent r t:ℝ)*(y-a))^2 ≤
       2*(r:ℝ)^2*(x-y)^2 + 2*(x-a)^2 := by
  let u : ℝ := tent r s
  let v : ℝ := tent r t
  have hu : u≤v+1 := by unfold u v; exact_mod_cast (by unfold tent; omega :
    tent r s ≤ tent r t+1)
  have hv : v≤u+1 := by unfold u v; exact_mod_cast (by unfold tent; omega :
    tent r t ≤ tent r s+1)
  have hr : v≤r := by unfold v; exact_mod_cast (min_le_left r (2*r-t))
  have h0 : 0≤v := Nat.cast_nonneg _
  have hsq : (u-v)^2≤1 := by nlinarith
  have hv' : v^2≤ (r:ℝ)^2 := by gcongr
  change (u*(x-a)-v*(y-a))^2 ≤ _
  nlinarith only [sq_nonneg (v*(x-y)-(u-v)*(x-a)),
    mul_le_mul_of_nonneg_right hsq (sq_nonneg (x-a)),
    mul_le_mul_of_nonneg_right hv' (sq_nonneg (x-y))]

def localE (i:Site n) (r:ℕ) (x:Heights n) :=
  ∑ e ∈ (bonds n).filter (fun e => shellIdx i e.1 ≤ 4*r), diffCost x e

lemma loc_weight (i:Site n) (hr:0<r) (x:Heights n) :
    (∑ j ∈ univ.filter (fun j => shellIdx i j ≤ 2*r),(x j - centreMean i r x)^2) ≤
      100*(r:ℝ)^2 * localE i r x := by
  have hn : 0 < spanSide n (2*r) := lt_min (Nat.zero_lt_of_lt i.1.isLt) (by omega)
  have h1 : (spanSide n (2*r) : ℝ) ≤ 5*(r:ℝ) :=
    by exact_mod_cast (by unfold spanSide; omega : spanSide n (2*r) ≤ 5*r)
  have h2 := span_energy i (2*r) x
  rw [show 2*(2*r)=4*r by omega] at h2
  refine (span_sum i _ (fun j => (x j - centreMean i r x)^2) (fun _ => sq_nonneg _)).trans ?_
  apply (cell_poincare hn (window i (2*r) x)).trans
  refine mul_le_mul ?_ h2 (grad_nonneg _) (by positivity)
  nlinarith [show (0:ℝ)≤spanSide n (2*r) from Nat.cast_nonneg _]

lemma localize_cost (i:Site n) (hr:0<r) (x:Heights n) :
    grad (localize i r x) ≤ 402 * localE i r x := by
  let g (j:Site n) := if shellIdx i j ≤ 2*r then (x j - centreMean i r x)^2 else 0
  have hg : ∀ j, 0 ≤ g j := by intro j; unfold g; split <;> positivity
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (r:ℝ)^2)
  have he (e) (hm : e ∈ bonds n) : (r:ℝ)^2 * diffCost (localize i r x) e ≤
      2*(r:ℝ)^2 * (if shellIdx i e.1 ≤ 4*r then diffCost x e else 0) + 2*g e.1 := by
    have h := gap_shell i e hm
    by_cases hs : shellIdx i e.1 ≤ 2*r
    · rw [ite_eq_left (by omega : shellIdx i e.1 ≤ 4*r)]
      simp only [diffCost,localize,g,ite_eq_left hs,← sub_div,div_pow,
        mul_div_cancel₀ _ (by positivity : (r:ℝ)^2≠0)]
      exact edge_tent h _ _ _
    · have ha : tent r (shellIdx i e.1) = 0 := by unfold tent; omega
      have hb : tent r (shellIdx i e.2) = 0 := by unfold tent; omega
      have : 0 ≤ (if shellIdx i e.1 ≤ 4*r then diffCost x e else 0) := by
        split; exact sq_nonneg _; exact le_rfl
      simp only [diffCost,localize,ha,hb,Nat.cast_zero,zero_mul,zero_div,sub_zero,
        zero_pow (by decide : 2 ≠ 0),mul_zero]
      exact add_nonneg (mul_nonneg (by positivity) this) (mul_nonneg (by norm_num) (hg _))
  unfold grad
  rw [mul_sum]
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum,←sum_filter]
  have hw := tail_sum g hg
  unfold g at hw
  rw [←sum_filter (s:=univ)] at hw
  change 2*(r:ℝ)^2 * localE i r x + 2* _ ≤ _
  linarith only [hw,loc_weight i hr x]

variable {ι : Type} [Fintype ι]
def Multiplicity (p : ι → Site n) (r:ℕ) (A:ℝ) : Prop :=
  ∀ y:Site n, (((univ.filter (fun i => shellIdx (p i) y ≤ 4*r)).card : ℕ):ℝ) ≤ A

lemma Multiplicity.widen {p:ι → Site n} {s:ℕ} {A:ℝ}
    (h:Multiplicity p r A) (hs:s≤4*r) (g:Heights n) (hg:∀j, 0 ≤ g j) :
    (∑ i, ∑ j ∈ univ.filter (fun j => shellIdx (p i) j ≤ s),g j) ≤ A * ∑ j,g j := by
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hg j)
  refine le_trans ?_ (h j)
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp hi).2 hs⟩

lemma Multiplicity.reuse {p:ι → Site n} {A:ℝ} (h:Multiplicity p r A) (x:Heights n) :
    (∑ i,localE (p i) r x) ≤ A * grad x := by
  simp_rw [localE,sum_filter]
  rw [sum_comm,grad,mul_sum]
  apply sum_le_sum
  intro e _
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h e.1) (sq_nonneg _)

lemma Multiplicity.local_budget {p:ι → Site n} {A:ℝ}
    (h:Multiplicity p r A) (hr:0<r) (x: Heights n) :
    (∑ i,grad (localize (p i) r x)) ≤ 402*A*grad x := by
  refine (sum_le_sum (fun i _ => localize_cost (p i) hr x)).trans ?_
  rw [←mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.reuse x) (by norm_num)

def congestion (l:ℕ) : ℝ := (16*(l:ℝ)+1)^2

lemma regular_centres {m k:ℕ} (p:Site k → Site n) (hm:0<m)
    (hs:∀i j,m * shellIdx i j ≤ shellIdx (p i) (p j)) (l:ℕ) :
    Multiplicity p (m*l) (congestion l) := by
  intro y
  let S := univ.filter fun i => shellIdx (p i) y ≤ 4*(m*l)
  rcases S.eq_empty_or_nonempty with h|⟨i,hi⟩
  · change (S.card:ℝ) ≤ _
    rw [h,card_empty,Nat.cast_zero]
    exact sq_nonneg _
  have h1 := (mem_filter.mp hi).2
  have h2 : S ⊆ univ.map (spanSlot (8*l) i) := by
    intro j hj
    have h3 := (mem_filter.mp hj).2
    have h4 := (hs i j).trans (shell_tri _ y _)
    rw [shell_comm y] at h4
    have h5 : shellIdx i j ≤ 8*l := by
      apply Nat.le_of_mul_le_mul_left _ hm
      nlinarith only [h4,h1,h3]
    obtain ⟨u,rfl⟩ := span_member _ _ h5
    exact mem_map.mpr ⟨u,mem_univ _,rfl⟩
  have h3 := card_le_card h2
  rw [card_map,card_univ,site_card] at h3
  unfold congestion
  have h4 : spanSide k (8*l) ≤ 16*l+1 := by unfold spanSide; omega
  exact_mod_cast h3.trans (Nat.pow_le_pow_left h4 2)

end Debye.Grid

