import DBFoldStrip
/-! The folded coefficient is the adjoint of a deterministic block map.
A trace estimate for all micro-sites and the norm of this adjoint do
not need divisibility of the mesh count. -/
noncomputable section
open Finset
namespace Debye.Grid
open Shell

variable {n r m : ℕ}

def owner (i : Site (r*n)) : Site r := ((slotEquiv r n).symm i).1
lemma owner_slot (i : Site r) (p : Site n) : owner (slot i p) = i := by
  change ((slotEquiv r n).symm ((slotEquiv r n) (i,p))).1 = i
  simp

def relay (h : Strip n (r*n) m) (i : Site m) := owner (r:=r) (n:=n) (returns h i)

def push (h : Strip n (r*n) m) (f : Heights m) (j : Site r) :=
  ∑ i ∈ univ.filter (fun i => relay h i = j), f i

lemma push_total (h : Strip n (r*n) m) (f : Heights m) :
    ∑ j, push h f j = ∑ i, f i :=
  sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=relay h) (fun _ _ => mem_univ _) f

lemma push_value (h : Strip n (r*n) m) (f : Heights m) (x : Heights r) :
    fieldSum (push h f) x = ∑ i, f i * x (relay h i) := by
  rw [fieldSum, ←sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=relay h)
    (fun _ _ => mem_univ _) (fun i => f i * x (relay h i))]
  refine sum_congr rfl fun j _ => ?_
  rw [push,sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

lemma push_sq (h : Strip n (r*n) m) (f : Heights m) :
    ∑ j, (push h f j)^2 ≤ 4*(n:ℝ)^2 * ∑ i, f i^2 := by
  let v := push h f
  have he : (∑ i, (v (relay h i))^2) ≤ 4 * (n:ℝ)^2 * ∑ j, (v j)^2 := by
    refine (returns_sum h (fun i => (v (owner (r:=r) (n:=n) i))^2) (fun i => sq_nonneg _)).trans ?_
    rw [slot_sum (r:=r) (n:=n)]
    simp [owner_slot,sq,←mul_sum,mul_assoc]
  have hu := (sum_mul_sq_le_sq_mul_sq univ f (fun i => v (relay h i))).trans
    (mul_le_mul_of_nonneg_left he (sum_nonneg fun i _ => sq_nonneg _))
  rw [←push_value,fieldSum] at hu
  change (∑ j, (v j)^2) ≤ _
  change (∑ j,v j * v j)^2 ≤ _ at hu
  simp_rw [←sq] at hu
  have hp : 0 ≤ ∑ j, v j^2 := sum_nonneg fun i _ => sq_nonneg _
  rcases hp.eq_or_lt with hp | hp
  · rw [←hp]
    positivity
  · apply le_of_mul_le_mul_right _ hp
    linarith only [hu]

lemma folded_grad (hn : 0<n) (h : Strip n (r*n) m) (x : Heights m) :
    ∑ i, (x i - coarseMean (r:=r) (collarSet n) (crop h.fit x) (relay h i))^2 ≤
      204*(n:ℝ)^2 * grad x := by
  let y := crop h.fit x
  let z := coarseMean (r:=r) (collarSet n) y
  have hc : (∑ i, (y (returns h i) - z (relay h i))^2) ≤ 4*(24*(n:ℝ)^2 * grad x) := by
    refine (returns_sum h (fun i => (y i - z (owner (r:=r) (n:=n) i))^2)
      (fun i => sq_nonneg _)).trans ?_
    rw [slot_sum (r:=r) (n:=n)]
    simp_rw [owner_slot]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (sum_le_sum (fun i _ => collar_bound hn (fun p => y (slot i p))
      _ (collar_size n))).trans ?_
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left ((restricted_energy y (n:=n)).trans (crop_budget h.fit x))
      (by positivity)
  refine le_trans (sum_le_sum fun i _ => show (x i - z (relay h i))^2 ≤
    2 * (x i-y (returns h i))^2 + 2 * (y (returns h i) - z (relay h i))^2 by
      nlinarith only [sq_nonneg (x i + z (relay h i) - 2*y (returns h i))]) ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  linarith only [hc, slide h x]

def carried (h : Strip n (r*n) m) (f : Heights m) : Heights m :=
  Order.ext (inset h.fit) (baseline (collarSet n) (push h f))

lemma carry_total (hn : 0<n) (h : Strip n (r*n) m) (f : Heights m) :
    ∑ i, carried h f i = ∑ i, f i := by
  rw [carried, Order.ext_total, baseline_total (collar_ne hn), push_total]

lemma carry_budget (hn : 0<n) (h : Strip n (r*n) m) (f x : Heights m) :
    (fieldSum (f - carried h f) x)^2 ≤ 204 * (n:ℝ)^2 * (∑ i, f i^2) * grad x := by
  let z := coarseMean (r:=r) (collarSet n) (crop h.fit x)
  have he : fieldSum (carried h f) x = fieldSum (push h f) z := by
    rw [fieldSum,carried, Order.ext_sum]
    exact (baseline_value (collarSet n) (push h f) (crop h.fit x)).trans (RealBox.source_apply _ _)
  have hv : fieldSum (f - carried h f) x = fieldSum f x - fieldSum (carried h f) x := by
    simp only [fieldSum,Pi.sub_apply,sub_mul,sum_sub_distrib]
  rw [hv,he,push_value,fieldSum,←sum_sub_distrib]
  simp_rw [←mul_sub]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  exact (mul_le_mul_of_nonneg_left (folded_grad hn h x)
    (sum_nonneg fun _ _ => sq_nonneg _)).trans (le_of_eq (by ring))

end Debye.Grid

