import DBHardyAxis
open Finset
noncomputable section
namespace Debye.Grid
open Shell
variable {n m r : ℕ}

def axes (p:Site n) (x:Heights n) (j:Site n) :=
    (x j - x (p.1,j.2))^2 + (x j - x (j.1,p.2))^2

lemma axes_nonneg (p:Site n) (x:Heights n) (j:Site n) : 0 ≤ axes p x j :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma axes_hardy (p:Site n) (x:Heights n) :
   (∑ j, axes p x j / ((shellIdx p j:ℝ)+1)^2) ≤ 16*grad x := by
  have h := hardy_axis p.1 Prod.mk (fun _ _ _ _ h => Prod.mk.inj h)
    (fun _ _ _ h => Or.inl ⟨h,rfl⟩) x
  have v := hardy_axis p.2 (fun i j => (j,i))
    (fun _ _ _ _ h => (Prod.mk.inj h).symm)
    (fun _ _ _ h => Or.inr ⟨rfl,h⟩) x
  rw [← Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n))] at v
  rw [show (16:ℝ)=8+8 by norm_num,add_mul]
  refine le_trans ?_ (add_le_add h v)
  rw [←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [shell_comm, axes,add_div]
  simp only [shellIdx,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap,Prod.mk.eta]
  apply add_le_add
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_right _ _

lemma axes_avg (hn:0<n) (p:Site n) (x:Heights n) :
    (∑ i,(x i-fullMean x)^2)≤12*∑ i,axes p x i := by
  have box (W:Site n → ℝ) : (∑ i:Site n, ∑ j:Site n,W (j.1,i.2)) =
      (n:ℝ)^2 * ∑ j,W j := by
    simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ←mul_sum]
    rw [sum_comm]
    ring
  have ha (i j:Site n) : (x i-x j)^2 ≤ 4*(axes p x i + axes p x j + axes p x (j.1,i.2)) := by
    unfold axes
    have hs (x y a b c:ℝ) : (x-y)^2 ≤
      4*((x-a)^2+(y-b)^2+((c-a)^2+(c-b)^2)) := by
      nlinarith only [sq_nonneg (x-2*a+c),sq_nonneg (y-2*b+c),sq_nonneg (x+y-2*c)]
    nlinarith only [hs (x i) (x j) (x (p.1,i.2)) (x (j.1,p.2)) (x (j.1,i.2)),
      sq_nonneg (x i-x (i.1,p.2)),sq_nonneg (x j-x (p.1,j.2))]
  have hj (i : Site n) : (n:ℝ)^2 * (x i-fullMean x)^2 ≤ ∑ j, (x i-x j)^2 := by
    rw [← mean_diff hn x]
    exact site_jensen hn _
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2 by positivity)
  rw [mul_sum]
  refine (sum_le_sum fun i _ => hj i).trans <|
    (sum_le_sum fun i _ => sum_le_sum fun j _ => ha i j).trans ?_
  simp only [←mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ,
    site_card, Nat.cast_pow, box]
  exact le_of_eq (by ring)

def cutoffMass (p:Site n) (r:ℕ) (x:Heights n) : ℝ :=
  ∑ j ∈ univ.filter (fun j => shellIdx p j ≤ 2*r),(x j - centreMean p r x)^2

lemma cutoffMass_le (p:Site n) (r:ℕ) (x:Heights n) :
   cutoffMass p r x ≤ 12 * ∑ j ∈ univ.filter (fun j => shellIdx p j ≤ 4*r), axes p x j := by
  have hn : 0 < spanSide n (2*r) := lt_min (Nat.zero_lt_of_lt p.1.isLt) (by omega)
  obtain ⟨z,hz⟩ := span_member p p (r:=2*r) (by simp [shellIdx,Nat.dist])
  refine (span_sum p _ (fun j => (x j - centreMean p r x)^2) (fun _ => sq_nonneg _)).trans <|
    (axes_avg hn z (window p (2*r) x)).trans ?_
  gcongr
  have hk (j) : axes z (window p (2*r) x) j = axes p x (spanSlot (2*r) p j) := by
    conv => rhs; arg 1; rw [←hz]
    rfl
  simp only [hk]
  rw [←sum_map]
  refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun a _ _ => axes_nonneg _ _ _)
  obtain ⟨y,_,rfl⟩ := mem_map.mp hj
  have h := span_near p y
  rw [show 2*(2*r) = 4*r by omega] at h
  exact mem_filter.mpr ⟨mem_univ _,h⟩

def fund (p:Site n) (r:ℕ) (x:Heights n) :=
  ∑ j, axes p x j / ((shellIdx p j:ℝ)+r)^2

lemma fund_nonneg (p:Site n) (r:ℕ) (x:Heights n) : 0 ≤ fund p r x :=
  sum_nonneg fun _ _ => div_nonneg (axes_nonneg _ _ _) (sq_nonneg _)

lemma shell_fund (p:Site n) (hr:0<r) (x:Heights n) :
  cutoffMass p r x / (r:ℝ)^2 ≤ 2592*(fund p r x - fund p (r+r) x) := by
  refine le_trans (div_le_div_of_nonneg_right (cutoffMass_le p r x)
    (by positivity : (0:ℝ)≤r^2)) ?_
  unfold fund
  rw [←sum_sub_distrib, sum_filter, mul_sum,sum_div, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [Nat.cast_add,←add_assoc]
  have hd := Nat.cast_nonneg (α:=ℝ) (shellIdx p j)
  have ha := axes_nonneg p x j
  set a := axes p x j
  set d : ℝ := (shellIdx p j : ℝ)
  have h : a*r / (d+r+r)^3 ≤ a/(d+r)^2 - a/(d+r+r)^2 := by
    field_simp
    nlinarith only [show 0≤a*r*((d+r)^2+3*r*(d+r)+r^2) by positivity]
  split
  next hh =>
    have hh' : d≤4*(r:ℝ) := by unfold d; exact_mod_cast hh
    have hh'' : d+r+r≤6*(r:ℝ) := by linarith
    calc
      _ = 2592*(a*r/(6*r:ℝ)^3) := by field_simp; ring
      _ ≤ 2592*(a*r/(d+r+r)^3) := by gcongr
      _ ≤ _ := by gcongr
  next =>
    have : 0≤a*r/(d+r+r)^3 := by positivity
    rw [mul_zero,zero_div]
    linarith

theorem budget_scale (m:ℕ) (hm:0<m) {ε:ℝ} (hε:0<ε) :
    ∃ L:ℕ, ∀ {n:ℕ} (p:Site n) (x:Heights n), ∃ r:ℕ, m≤r ∧ 2*r≤L ∧
      cutoffMass p r x / (r:ℝ)^2 ≤ ε*grad x := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2592*16/ε)
  rw [div_lt_iff₀ hε] at hk
  refine ⟨2*(m*2^k),?_⟩
  intro n p x
  by_contra! hh
  have hk' : 0<k := by
    by_contra! h
    have : k=0 := by omega
    subst k
    norm_num at hk
  have hd (s:ℕ) (hs:s≤k) :
      2592*fund p (m*2^s) x + s*(ε*grad x) ≤ 2592*fund p m x := by
    induction s with
    | zero => simp
    | succ s ih =>
      have hl : m ≤ m*2^s := Nat.le_mul_of_pos_right _ (by positivity)
      have hu : m*2^s ≤ m*2^k := by gcongr; omega
      have he := (hh _ hl (by omega)).trans_le (shell_fund p (lt_of_lt_of_le hm hl) x)
      rw [Nat.cast_add,Nat.cast_one,show m*2^(s+1)=m*2^s + m*2^s by ring]
      linarith [ih (by omega)]
  have hf : fund p m x ≤ 16*grad x := by
    refine le_trans ?_ (axes_hardy p x)
    unfold fund
    refine sum_le_sum fun i _ => ?_
    exact div_le_div_of_nonneg_left (axes_nonneg _ _ _) (by positivity)
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (by exact_mod_cast hm)) 2)
  have hp : ε*grad x < 2592*(fund p (m*2^(k-1)) x - fund p (m*2^k) x) := by
    have hl : m ≤ m*2^(k-1) := Nat.le_mul_of_pos_right _ (by positivity)
    have hu : m*2^(k-1) ≤ m*2^k := by gcongr; omega
    have he := (hh _ hl (by omega)).trans_le (shell_fund p (lt_of_lt_of_le hm hl) x)
    rw [show m*2^(k-1) + m*2^(k-1) = m*2^k by
      rw [←two_mul,show 2*(m*2^(k-1))=m*2^((k-1)+1) by ring,Nat.sub_add_cancel hk']] at he
    exact he
  have hc := hd (k-1) (by omega)
  rw [Nat.cast_sub hk',Nat.cast_one] at hc
  linarith only [hc,hp,fund_nonneg p (m*2^k) x, hf, mul_le_mul_of_nonneg_right hk.le (grad_nonneg x)]

end Debye.Grid

