import DBBlockPoincare
/-! No loss in square averaging of gradients.  All energies use each bond once. -/
open Finset
noncomputable section
namespace Debye.Grid
open Shell
variable {r n : ℕ}

def slot (i : Site r) (p : Site n) : Site (r*n) :=
  (finProdFinEquiv (i.1,p.1), finProdFinEquiv (i.2,p.2))

lemma slot_inj {i j : Site r} {p q : Site n} (he : slot i p = slot j q) :
    i = j ∧ p = q := by
  have h := finProdFinEquiv.injective (congrArg Prod.fst he)
  have k := finProdFinEquiv.injective (congrArg Prod.snd he)
  exact ⟨Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj k).1,
    Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj k).2⟩

def bar (x : Heights (r*n)) (i : Site r) : ℝ := fullMean (fun p => x (slot i p))

def move (e : Site r × Site r) (p : Site n) (k : ℕ) : Site (r*n) :=
  let i := slot e.1 p
  let a := i.1.val + if alongX e then k else 0
  let b := i.2.val + if alongX e then 0 else k
  (if h : a < r*n then ⟨a,h⟩ else i.1, if h : b < r*n then ⟨b,h⟩ else i.2)

lemma slot_end (e : Site r × Site r) (he : e ∈ bonds r) (p : Site n) :
    (slot e.2 p).1.val = (slot e.1 p).1.val + (if alongX e then n else 0) ∧
    (slot e.2 p).2.val = (slot e.1 p).2.val + (if alongX e then 0 else n) := by
  simp only [slot,finProdFinEquiv_apply_val]
  by_cases hx : alongX e
  · simp only [hx,ite_true,hx.1.symm,hx.2.symm]
    constructor <;> ring
  · have hv := upward ⟨he,hx⟩
    simp only [hx,ite_false,hv.1.symm,hv.2.symm]
    constructor <;> ring

lemma move_coords (e : Site r × Site r) (he : e ∈ bonds r) (p : Site n)
    (k : ℕ) (hk : k ≤ n) :
    (move e p k).1.val = (slot e.1 p).1.val + (if alongX e then k else 0) ∧
    (move e p k).2.val = (slot e.1 p).2.val + (if alongX e then 0 else k) := by
  have ha := (slot e.2 p).1.isLt
  have hb := (slot e.2 p).2.isLt
  rw [(slot_end e he p).1] at ha
  rw [(slot_end e he p).2] at hb
  unfold move
  dsimp only
  have hc : (slot e.1 p).1.val + (if alongX e then k else 0) < r*n := by
    split_ifs at * <;> omega
  have hd : (slot e.1 p).2.val + (if alongX e then 0 else k) < r*n := by
    split_ifs at * <;> omega
  simp only [dite_eq_left hc, dite_eq_left hd, and_self]

def micro (e : Site r × Site r) (p : Site n) (k : ℕ) :=
  (move e p k,move e p (k+1))

lemma micro_mem (e : Site r × Site r) (he : e ∈ bonds r) (p : Site n)
    (k : ℕ) (hk : k < n) : micro e p k ∈ bonds (r*n) := by
  apply (mem_bonds _).mpr
  obtain ⟨hu,hv⟩ := move_coords e he p k hk.le
  obtain ⟨hu',hv'⟩ := move_coords e he p (k+1) hk
  simp only [micro, step, hu,hv,hu',hv']
  by_cases hx : alongX e <;> simp [hx, add_assoc]

lemma micro_inj {e f : Site r × Site r} (he : e ∈ bonds r) (hf : f ∈ bonds r)
    {p q : Site n} {k : ℕ} (hk : k < n)
    (h : micro e p k = micro f q k) : e = f ∧ p = q := by
  have hx := congrArg (fun t => (t : Site (r*n) × Site (r*n)).1.1.val) h
  have hy := congrArg (fun t => (t : Site (r*n) × Site (r*n)).1.2.val) h
  have hz := congrArg (fun t => (t : Site (r*n) × Site (r*n)).2.1.val) h
  simp only [micro,(move_coords e he p k hk.le).1,(move_coords e he p k hk.le).2,
    (move_coords f hf q k hk.le).1,(move_coords f hf q k hk.le).2,
    (move_coords e he p (k+1) hk).1,(move_coords f hf q (k+1) hk).1] at hx hy hz
  have hd : alongX e ↔ alongX f := by split_ifs at hx hz <;> first | tauto | omega
  have ha : slot e.1 p = slot f.1 q := by
    rw [if_congr hd rfl rfl] at hx hy
    exact Prod.ext (Fin.ext (Nat.add_right_cancel hx)) (Fin.ext (Nat.add_right_cancel hy))
  obtain ⟨hs,hp⟩ := slot_inj ha
  have h₁ := congrArg (fun x : Site r => x.1.val) hs
  have h₂ := congrArg (fun x : Site r => x.2.val) hs
  refine ⟨Prod.ext hs (Prod.ext (Fin.ext ?_) (Fin.ext ?_)),hp⟩
  all_goals
    by_cases hu : alongX e
    · have hv := hd.mp hu
      unfold alongX at hu hv
      omega
    · have hw := upward ⟨he,hu⟩
      have hv := upward ⟨hf,mt hd.mpr hu⟩
      omega

lemma micro_cost (x : Heights (r*n)) {k : ℕ} (hk : k < n) :
    (∑ e ∈ bonds r, ∑ p, diffCost x (micro e p k)) ≤ grad x := by
  let F : (Site r × Site r) × Site n → (Site (r*n) × Site (r*n)) :=
    fun a => micro a.1 a.2 k
  refine le_trans (le_of_eq (sum_product (bonds r) univ
    (fun a => diffCost x (F a))).symm) ?_
  refine cost_inj x F ?_ ?_
  · intro a ha
    exact micro_mem a.1 (mem_product.mp ha).1 a.2 k hk
  · intro a ha b hb he
    exact Prod.ext_iff.mpr (micro_inj (mem_product.mp ha).1 (mem_product.mp hb).1 hk he)

lemma micro_telescoping (x : Heights (r*n)) (e : Site r × Site r) (he : e ∈ bonds r)
    (p : Site n) :
    (∑ k ∈ range n, (x (move e p k) - x (move e p (k+1)))) =
      x (slot e.1 p) - x (slot e.2 p) := by
  have h0 : move e p 0 = slot e.1 p := by
    obtain ⟨h,g⟩ := move_coords e he p 0 (by omega)
    exact Prod.ext (Fin.ext (by simpa using h)) (Fin.ext (by simpa using g))
  have hn : move e p n = slot e.2 p := by
    obtain ⟨h,g⟩ := move_coords e he p n le_rfl
    obtain ⟨h',g'⟩ := slot_end e he p
    exact Prod.ext (Fin.ext (h.trans h'.symm)) (Fin.ext (g.trans g'.symm))
  simpa only [neg_sub_neg,h0,hn] using sum_range_sub (fun k => -x (move e p k)) n

lemma micro_average (hn : 0 < n) (x : Heights (r*n)) (e : Site r × Site r)
    (he : e ∈ bonds r) :
    n * diffCost (bar (r := r) (n := n) x) e ≤
       ∑ k ∈ range n, ∑ p, diffCost x (micro e p k) := by
  let d (a : ℕ × Site n) := x (move e a.2 a.1) - x (move e a.2 (a.1+1))
  have hs := sum_range_cs (range n ×ˢ univ) d
  rw [card_product,card_range,card_univ,site_card,Nat.cast_mul,Nat.cast_pow,sum_product,
    sum_product] at hs
  rw [sum_comm] at hs
  simp only [d, micro_telescoping x e he] at hs
  rw [sum_sub_distrib] at hs
  simp only [diffCost,bar,fullMean,micro,← sub_div]
  field_simp
  nlinarith only [hs]

/-- Coarse differences have no multiplicative loss. This exact constant
preserves strict subcriticality all the way to the collapse threshold. -/
theorem sharp_block (hn : 0 < n) (x : Heights (r*n)) :
    grad (bar (r:=r) (n:=n) x) ≤ grad x := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  rw [grad, mul_sum]
  apply (sum_le_sum (fun e he => micro_average hn x e he)).trans
  rw [sum_comm]
  exact (sum_le_sum (fun k hk => micro_cost x (r:=r) (mem_range.mp hk))).trans
    (by simp)

lemma slot_surj (z : Site (r*n)) : ∃ i : Site r, ∃ p : Site n, slot i p = z := by
  obtain ⟨⟨i,a⟩,hi⟩ := finProdFinEquiv.surjective z.1
  obtain ⟨⟨j,b⟩,hj⟩ := finProdFinEquiv.surjective z.2
  exact ⟨(i,j),(a,b),Prod.ext hi hj⟩

lemma slot_sum {A : Type*} [AddCommMonoid A] (v : Site (r*n) → A) :
    ∑ z, v z = ∑ i : Site r, ∑ p : Site n, v (slot i p) := by
  let F : Site r × Site n → Site (r*n) := fun a => slot a.1 a.2
  have he : Function.Bijective F := by
    refine ⟨fun a b h => Prod.ext_iff.mpr (slot_inj h), fun z => ?_⟩
    obtain ⟨i,p,h⟩ := slot_surj z
    exact ⟨(i,p),h⟩
  exact (Fintype.sum_equiv (Equiv.ofBijective F he) (fun a => v (F a)) v
    (fun _ => rfl)).symm.trans (Fintype.sum_prod_type _)

lemma slot_edge (i : Site r) (e : Site n × Site n) (he : e ∈ bonds n) :
    (slot i e.1, slot i e.2) ∈ bonds (r*n) := by
  rw [mem_bonds] at he ⊢
  simp only [step, slot, finProdFinEquiv_apply_val] at he ⊢
  omega

theorem restricted_energy (x : Heights (r*n)) :
    (∑ i : Site r, grad (fun p : Site n => x (slot i p))) ≤ grad x := by
  let F : Site r × (Site n × Site n) → Site (r*n) × Site (r*n) :=
    fun a => (slot a.1 a.2.1,slot a.1 a.2.2)
  refine le_trans (le_of_eq (sum_product univ (bonds n)
    (fun a => diffCost x (F a))).symm) ?_
  refine cost_inj x F ?_ ?_
  · exact fun a ha => slot_edge _ _ (mem_product.mp ha).2
  · intro a ha b hb he
    have hu := slot_inj (congrArg Prod.fst he)
    have hv := slot_inj (congrArg Prod.snd he)
    exact Prod.ext hu.1 (Prod.ext hu.2 hv.2)

def coarseSource (f : Heights (r*n)) (i : Site r) : ℝ :=
  ∑ p : Site n, f (slot i p)

def coarseMean (s : Finset (Site n)) (x : Heights (r*n)) (i : Site r) : ℝ :=
  regionMean s (fun p => x (slot i p))

theorem coarse_budget (f : Heights (r*n)) :
    ∑ i : Site r, coarseSource (n:=n) f i ^ 2 ≤
       (n:ℝ)^2 * ∑ j, f j^2 := by
  rw [slot_sum (n:=n), mul_sum]
  refine sum_le_sum fun i _ => ?_
  simpa only [coarseSource, card_univ, site_card, Nat.cast_pow] using
    sum_range_cs univ (fun p : Site n => f (slot i p))

theorem collar_remainder (hn : 0 < n) (s : Finset (Site n)) (hs : n^2 ≤ 2*s.card)
    (f x : Heights (r*n)) :
    (fieldSum f x - fieldSum (coarseSource (n:=n) f) (coarseMean s x))^2 ≤
      24 * (n:ℝ)^2 * (∑ i, (f i)^2) * grad x := by
  let g (a : Site r × Site n) := f (slot a.1 a.2)
  let h (a : Site r × Site n) := x (slot a.1 a.2) - coarseMean s x a.1
  have hst : fieldSum f x - fieldSum (coarseSource (n:=n) f) (coarseMean s x) =
      ∑ a, g a * h a := by
    rw [fieldSum, fieldSum,slot_sum (n:=n),Fintype.sum_prod_type (fun a => g a * h a)]
    simp only [g, h,mul_sub, sum_sub_distrib, coarseSource,← sum_mul]
  rw [hst]
  apply (sum_mul_sq_le_sq_mul_sq univ g h).trans
  have hsq : ∑ a, g a ^ 2 = ∑ i, f i^2 := by
    rw [Fintype.sum_prod_type,slot_sum (n:=n) (fun i => f i^2)]
  rw [hsq,Fintype.sum_prod_type (fun a => h a^2)]
  have hb : (∑ i : Site r, ∑ p : Site n, h (i,p)^2) ≤
      24 * (n:ℝ)^2 * grad x := by
    refine (sum_le_sum (fun i _ => collar_bound hn (fun p => x (slot i p)) s hs)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (restricted_energy x (n:=n)) (by positivity)
  exact (mul_le_mul_of_nonneg_left hb (show 0 ≤ ∑ i, f i^2 from sum_nonneg fun _ _ => sq_nonneg _)).trans (le_of_eq (by ring))

end Debye.Grid

