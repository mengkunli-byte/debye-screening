import DBHarmonicCost
import DBSensorTransfer
import DBFlowPoint

/-! The covariance of one sensor: a whole-cell Dirichlet field of the
original stiffness plus a projection of a lower stiffness field onto
harmonic functions modulo the collar mean. -/
open Finset MeasureTheory
noncomputable section
namespace Debye.Grid
open Shell
variable {n : ℕ} {s t : Finset (Site n)} {d d' : ℝ}

lemma d_weight (d : ℝ) (x : Heights n) :
    (box n d 0 0 .D).q x = stiffness d *
      ((∑ i, (groundedEnds i:ℝ) * (x i)^2) + grad x) := by
  simp [RealBox.q,box,grad,diffCost,mul_sum,mul_add,mul_assoc]

lemma boundary_row (hn : 0 < n) (x : Heights n) :
    (rowMean x ⟨0,hn⟩)^2 ≤ ∑ i, (groundedEnds i:ℝ) * (x i)^2 := by
  let k : Fin n := ⟨0,hn⟩
  have hr : (rowMean x k)^2 ≤ ∑ i, (x (i,k))^2 := by
    have h := sum_range_cs univ (fun i => x (i,k))
    simp only [card_univ,Fintype.card_fin] at h
    rw [rowMean, div_pow,div_le_iff₀ (by positivity)]
    refine h.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (show (n:ℝ) ≤ n^2 by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n)
      (sum_nonneg fun _ _ => sq_nonneg _)
  refine hr.trans ?_
  rw [Fintype.sum_prod_type]
  apply sum_le_sum
  intro i _
  have he : 1 ≤ groundedEnds (i,k) := by
    simp only [groundedEnds,k,ite_true]
    omega
  exact le_trans (le_mul_of_one_le_left (sq_nonneg _) (show (1:ℝ) ≤ groundedEnds (i,k)
    by exact_mod_cast he)) (single_le_sum (f:=fun j => (groundedEnds (i,j):ℝ) * (x (i,j))^2)
      (fun _ _ => by positivity) (mem_univ k))

lemma dense_average (hn : 0 < n) (ht : n^2 ≤ 4096*t.card) (x : Heights n) :
    (regionMean t x - fullMean x)^2 ≤ 16384 * grad x := by
  have hb : 0 < t.card := by nlinarith
  have h' : (n : ℝ)^2 ≤ 4096 * t.card := by exact_mod_cast ht
  apply le_of_mul_le_mul_left _ (show 0 < (t.card:ℝ) by positivity)
  nlinarith only [region_trace hn x t hb, mul_le_mul_of_nonneg_right h' (grad_nonneg x)]

lemma dense_dirichlet (hn : 0 < n) (hd : 0 < d) (ht : n^2 ≤ 4096*t.card) (x : Heights n) :
    (regionMean t x)^2 ≤ 50000 / stiffness d * (box n d 0 0 .D).q x := by
  have hk : 0 < stiffness d := by unfold stiffness; positivity
  rw [d_weight,← mul_assoc,div_mul_cancel₀ _ hk.ne']
  have hh := dense_average hn ht x
  have ht' := trace_mean hn x ⟨0,hn⟩
  have hu := boundary_row hn x
  generalize rowMean x ⟨0,hn⟩ = Y at *
  generalize regionMean t x = X at *
  generalize fullMean x = M at *
  nlinarith only [hh,ht',hu,grad_nonneg x,sq_nonneg Y,sq_nonneg (X - 2*M + Y),
    sq_nonneg (X - M - Y),sq_nonneg (M - 2*Y)]

def weights (t : Finset (Site n)) : Heights n :=
  fun j => if j ∈ t then (t.card:ℝ)⁻¹ else 0

lemma weights_mass (ht : t.Nonempty) : ∑ i, weights t i = 1 := by
  have ht' : (t.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ht).ne'
  simp [weights,ht']

lemma weights_nonneg (t : Finset (Site n)) : 0 ≤ weights t := by
  intro i
  change 0 ≤ weights t i
  unfold weights
  split <;> positivity

lemma weights_read (t : Finset (Site n)) (x : Heights n) :
    Sensor.avg (weights t) x = regionMean t x := by
  change RealBox.source (weights t) x = _
  rw [RealBox.source_apply]
  simp [weights,regionMean,ite_mul,←mul_sum,div_eq_inv_mul]

lemma anchor_base (p : Site n) (x : Heights n) :
    (anchor p d).q x = stiffness d * grad x + (x p)^2 :=
  (anchor_q p d x).trans (by rw [neumann_cost])

variable (p : Site n) (hs : s.Nonempty) (hd : 0 < d) (hd' : 0 < d')

def patchCov (p : Site n) (hs : s.Nonempty) (hd : 0 < d) (hd' : 0 < d') : Order.CovOp (Site n) :=
  Order.inv _ (grounded n d 0 0 .D hd le_rfl (Or.inl rfl)) +
  Order.project (Order.inv _ (anchored p d' hd')) (patchRead hs)

lemma patch_var (f : Sensor.Observable (Site n)) :
    f (patchCov p hs hd hd' f) =
    (box n d 0 0 .D).dualVar f + (anchor p d').dualVar (f.comp (patchRead hs)) := by
  rw [patchCov,LinearMap.add_apply,map_add,Order.inv_eq]
  change _ + (f.comp (patchRead hs)) (Order.inv _ (anchored p d' hd') (f.comp (patchRead hs))) = _
  rw [Order.inv_eq]
  rfl

lemma patch_sym : Order.Sym (patchCov p hs hd hd') := by
  intro f g
  have hb := grounded n d 0 0 .D hd le_rfl (Or.inl rfl)
  have ha := anchored p d' hd'
  simp only [patchCov,LinearMap.add_apply,map_add,Order.inv_sym hb f g,
    Order.project_sym (Order.inv_sym ha) (patchRead hs) f g]

lemma patch_pos (f : Sensor.Observable (Site n)) : 0 ≤ f (patchCov p hs hd hd' f) := by
  rw [patch_var]
  exact add_nonneg (RealBox.dualVar_nonneg _ (grounded n _ _ _ _ hd le_rfl (Or.inl rfl)) _)
    (RealBox.dualVar_nonneg _ (anchored p d' hd') _)

lemma patch_law : Order.Centred (Order.geom (patchCov p hs hd hd')) (patchCov p hs hd hd') :=
  Order.geom_law _ (patch_sym p hs hd hd') (patch_pos p hs hd hd')

lemma patch_dual (f : Sensor.Observable (Site n)) (x y : Heights n) :
    2 * f (x + patchRead hs y) - ((box n d 0 0 .D).q x + (anchor p d').q y) ≤
      f (patchCov p hs hd hd' f) := by
  have hb := grounded n d 0 0 .D hd le_rfl (Or.inl rfl)
  have ha := anchored p d' hd'
  have hx := ((box n d 0 0 .D).dualVar_isLUB hb f).1 ⟨x,rfl⟩
  have hy := ((anchor p d').dualVar_isLUB ha (f.comp (patchRead hs))).1 ⟨y,rfl⟩
  rw [patch_var,map_add,mul_add,add_sub_add_comm]
  exact add_le_add hx hy

lemma dual_from_primal {B : RealBox (Site n)} (hb : B.Grounded)
    (f : Sensor.Observable (Site n)) (L : ℝ) (hL : 0 ≤ L)
    (hx : ∀ x, (f x)^2 ≤ L * B.q x) : B.dualVar f ≤ L := by
  have hh := hx (B.solve f)
  rw [B.solve_q hb] at hh
  change (B.dualVar f)^2 ≤ L * B.dualVar f at hh
  by_contra! h
  nlinarith only [hh,mul_lt_mul_of_pos_right h (hL.trans_lt h)]

def Visible (s t : Finset (Site n)) :=
  ∀ i ∈ t, ∃ R : ℕ, 2*R ≤ n ∧ n ≤ 64*(R+1) ∧ ∀ j ∈ s, R ≤ shellIdx i j

include hd' in
lemma patch_variation (hc : n^2 ≤ 2*s.card) (hv : Visible s t)
    {i : Site n} (hi : i ∈ t) (x : Heights n) :
    (patchRead hs x i)^2 ≤ (6400 / stiffness d') * (anchor p d').q x := by
  obtain ⟨R,hr,hl,hi'⟩ := hv i hi
  have hk : 0 < stiffness d' := by unfold stiffness; positivity
  refine (patch_bound hs hc x hi' hr hl).trans ?_
  rw [anchor_base,mul_add,←mul_assoc,div_mul_cancel₀ _ hk.ne']
  exact le_add_of_nonneg_right (by positivity)

lemma patch_diag (hc : n^2 ≤ 2*s.card) (hv : Visible s t) (ht : t.Nonempty) :
    Sensor.diag (patchCov p hs hd hd') (weights t) ≤
      2*(d * Real.log n) + (20000*d + 6400 / stiffness d') := by
  have hk : 0 < stiffness d' := by unfold stiffness; positivity
  let L := 2*(d * Real.log n) + (20000*d + 6400 / stiffness d')
  calc
    _ ≤ ∑ i, weights t i * L := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ t
      · apply mul_le_mul_of_nonneg_left _ (weights_nonneg _ i)
        rw [patch_var]
        have ha := dual_from_primal (anchored p d' hd')
          ((Sensor.point i).comp (patchRead hs)) (6400 / stiffness d') (by positivity)
          (patch_variation p hs hd' hc hv hi)
        have hb : (box n d 0 0 .D).dualVar (Sensor.point i) ≤
            2*d*Real.log n + 20000*d := green_diag_le hd i
        unfold L
        linarith
      · simp [weights,hi]
    _ = L := by rw [←sum_mul,weights_mass ht,one_mul]

lemma patch_average (hn : 0 < n) (hc : n^2 ≤ 2*s.card)
    (hv : Visible s t) (ht : n^2 ≤ 4096*t.card) :
    Sensor.avg (weights t) (patchCov p hs hd hd' (Sensor.avg (weights t))) ≤
      50000 / stiffness d + 6400 / stiffness d' := by
  have hk : 0 < stiffness d' := by unfold stiffness; positivity
  have hk' : 0 < stiffness d := by unfold stiffness; positivity
  have h0 : 0 < t.card := by nlinarith only [ht,show 0 < n^2 by positivity]
  rw [patch_var]
  apply add_le_add
  · refine dual_from_primal (grounded n d 0 0 .D hd le_rfl (Or.inl rfl)) _ _ (by positivity) ?_
    intro x
    rw [weights_read]
    exact dense_dirichlet hn hd ht x
  · refine dual_from_primal (anchored p d' hd') _ _ (by positivity) ?_
    intro x
    rw [LinearMap.comp_apply,weights_read,regionMean,div_pow, div_le_iff₀ (by positivity)]
    apply (sum_range_cs t _).trans
    have hu := sum_le_sum (fun i hi => patch_variation p hs hd' hc hv (i:=i) hi x)
    rw [sum_const,nsmul_eq_mul] at hu
    exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans_eq (by ring)

end Debye.Grid

