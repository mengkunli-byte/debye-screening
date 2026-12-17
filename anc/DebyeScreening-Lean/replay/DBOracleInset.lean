import DBOracle

/-! An embedded corner, leaving the terminal strip entirely unobserved.
The joint precision inequality costs the *free* energy only. -/
noncomputable section
open Finset MeasureTheory
namespace Debye.Grid
open Shell Sensor
variable {r n m : ℕ} {s : Finset (Site n)} {d d₀ d' z : ℝ}

def inset (h : n ≤ m) : Site n ↪ Site m where
  toFun i := (⟨i.1.val,by omega⟩,⟨i.2.val,by omega⟩)
  inj' := by intro i j h; simp [Prod.ext_iff,Fin.ext_iff] at h ⊢; exact h

def crop (h : n ≤ m) : Heights m →ₗ[ℝ] Heights n :=
  LinearMap.pi (fun i => LinearMap.proj (inset h i))

lemma crop_budget (h : n ≤ m) (x : Heights m) :
    grad (crop h x) ≤ grad x := by
  refine cost_inj x (fun e => (inset h e.1,inset h e.2)) (t:=bonds n)
    (fun e he => (mem_bonds _).2 ((mem_bonds e).1 he)) ?_
  exact (Function.Injective.prodMap (inset h).injective (inset h).injective).injOn

lemma crop_code (h : r*n ≤ m) (v : Heights r) (C : Observable (Site (r*n))) (x : Heights m) :
    fineCode ((readTap r n).trans (inset h)) (Order.ext (inset h) (baseline s v))
      (C.comp (crop h)) x = fineCode (readTap r n) (baseline s v) C (crop h x) := by
  apply unpack_inj
  rw [unpack_fine,unpack_fine]
  exact Prod.ext (Order.ext_sum _ _ _) rfl

lemma lift_slope (b : Site r) (p : Site n) (hs : s.Nonempty)
    (hc : n^2 ≤ 2*s.card) (hs' : Cuts s) (hd₀ : 0 < d₀) (hd' : 0 < d')
    (hd : stiffness d₀ + 9 * stiffness d' ≤ stiffness d) (x : Heights (r*n)) :
    (anchor b d₀).q (shiftOut b (bar (n:=n) (harmonicGrid hs x))) +
    stiffness d' * (∑ i, discrepancy hs x i^2) +
    (∑ i, ((box n d 0 0 .D).q (localPart hs (inCell i x)) +
      (anchor p d').q (shiftOut p (extension hs (inCell i x))))) ≤
    stiffness d * grad x := by
  have hn : 0 < n := Nat.zero_lt_of_lt p.1.isLt
  have kp : 0 < stiffness d' := by unfold stiffness; positivity
  have k₀p : 0 < stiffness d₀ := by unfold stiffness; positivity
  simp only [shift_cost,local_cost hs hs',sum_add_distrib,←mul_sum]
  rw [cost_split hs hs' x]
  have h₁ := mul_le_mul_of_nonneg_left (sharp_block hn (r:=r) (harmonicGrid hs x)) k₀p.le
  have h₂ := mul_le_mul_of_nonneg_left (discrepancy_bound hn hs hc x) kp.le
  have h₃ := mul_le_mul_of_nonneg_left (restricted_split hs x) kp.le
  linarith only [h₁,h₂,h₃,
    mul_le_mul_of_nonneg_right hd (grad_nonneg (harmonicGrid hs x))]
theorem inset_lift (hs : s.Nonempty) (hc : n^2 ≤ 2*s.card) (hs' : Cuts s)
    (b : Site r) (p : Site n) (h : r*n ≤ m) (w : Site m) (v : Heights r)
    (hd : 0 < d) (hd₀ : 0 < d₀) (hd' : 0 < d')
    (hΔ : stiffness d₀ + 9 * stiffness d' ≤ stiffness d) :
    LiftOrder (anchor w d) (RealBox.source v) ((readTap r n).trans (inset h))
      (Order.ext (inset h) (baseline s v)) ((pivot hs b).comp (crop h))
      (largeCov b hd₀ d') (patchCov p hs hd hd') := by
  intro f x
  rw [crop_code]
  have hsub : stiffness d * grad (crop h x) ≤ (anchor w d).q x := by
    rw [anchor_base]
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (crop_budget h x) (by unfold stiffness; positivity)) (sq_nonneg _)
  refine le_trans (sub_le_sub_left hsub _) ?_
  generalize crop h x = y
  have hu := lift_slope b p hs hc hs' hd₀ hd' hΔ y
  refine le_trans (sub_le_sub_left hu _) ?_
  rw [code_equality hs b p, joint_quad]
  unfold produce
  rw [map_add,map_sum,mul_add,mul_sum]
  rw [add_sub_add_comm]
  apply add_le_add
  · exact large_dual b hd₀ hd' (f.comp (centre (RealBox.source v)))
      (shiftOut b (bar (n:=n) (harmonicGrid hs y))) (discrepancy hs y)
  · rw [←sum_sub_distrib]
    exact sum_le_sum fun i _ =>
      patch_dual p hs hd hd' (f.comp (wing i)) (localPart hs (inCell i y))
        (shiftOut p (extension hs (inCell i y)))

open RealBox
theorem partial_oracle (hd : 0 < d) (hd₀ : d < d₀) (hd₁ : d₀ < 1) (hz : 0 < z)
    (bK : ℝ) (hn : 16 ≤ n) (h : r*n ≤ m) (w : Site m) (b : Site r) (v : Heights r)
    {L : ℝ → ℝ} (hL : Admissible L) (hc : Continuous L)
    (hp : Function.Periodic L ((∑ i,v i)*(2*Real.pi))) (hl : ∀ t, 0 ≤ L t)
    {F : (Site r → ℂ) → ℝ} (hF : Measurable F) :
    ENNReal.ofReal (∫ x, L (fieldSum (Order.ext (inset h) (baseline (collarSet n) v)) x)
      ∂freeLaw w d (act d z bK (mesh n))) ≤
    err b d (hd.trans hd₀) (targetVariance d d₀ z bK) v L F := by
  let p : Site n := (⟨0,by omega⟩,⟨0,by omega⟩)
  have h0 : 0 < n := by omega
  have hs := collar_ne h0
  obtain ⟨hδ,hk⟩ := loosen_ok hd hd₀
  let M := patchCov p hs hd hδ
  let V := largeCov b (hd.trans hd₀) (loosen d d₀)
  let a := reading (readingSites n) (act d z bK (mesh n))
  have ht := micro_activity h0 hz bK d
  have he := reading_valid (readingSites n) ht.le
  have hm := Order.geom_prob M
  have hv := Order.geom_prob V
  have hi : ∑ i, Order.ext (inset h) (baseline (collarSet n) v) i = RealBox.source v (fun _ => 1) := by
    rw [Order.ext_total,baseline_total hs,RealBox.source_apply]
    simp
  have hsym := dominates_patch ((readTap r n).trans (inset h)) (Order.ext (inset h) (baseline (collarSet n) v)) ((pivot hs b).comp (crop h))
    w hd (RealBox.source v) hi (large_law b (hd.trans hd₀) hδ) (patch_law p hs hd hδ)
    (large_sym b _ _) (patch_sym p hs hd hδ)
    (inset_lift hs (collar_size n) (collar_cuts (by omega)) b p h w v hd (hd.trans hd₀) hδ hk)
  have hpr : Function.Periodic L ((∑ i, Order.ext (inset h) (baseline (collarSet n) v) i) * (2*Real.pi)) := by
    rwa [Order.ext_total,baseline_total hs]
  unfold err
  simp_rw [show ∀ s : Heights r, fieldSum v s = RealBox.source v s from fun s =>
    (RealBox.source_apply v s).symm]
  exact gauged_bound ((readTap r n).trans (inset h)) (Order.ext (inset h) (baseline (collarSet n) v)) w _ (fun _ => a) ((pivot hs b).comp (crop h))
    hd ht.le (fun _ => he.1) (fun _ => he.2) hL hc hpr hl
    (fun _ => patch_law p hs hd hδ)
    (fun _ => reading_control hd hδ hz hd₀ hd₁ hn p bK) (oracleLaw b d (hd.trans hd₀))
    (RealBox.source v) (RealBox.source v).continuous_of_finiteDimensional.measurable F hF hsym

end Debye.Grid

