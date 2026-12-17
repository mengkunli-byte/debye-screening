import DBSensorRegion

/-! A coarse NN field with at most a strict stiffness loss, plus independent
noise at the block sites. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid
open Shell

variable {I : Type} [Fintype I] {r n : ℕ} {s : Finset (Site n)}

def isotropic (a : ℝ) : Order.CovOp I :=
  LinearMap.pi (fun i => a • LinearMap.applyₗ (R:=ℝ) ((Pi.basisFun ℝ I) i))

lemma iso_pair (a : ℝ) (f g : Sensor.Observable I) :
    f (isotropic a g) = a * ∑ i, f ((Pi.basisFun ℝ I) i) * g ((Pi.basisFun ℝ I) i) := by
  rw [Order.f_basis f, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change f _ * (a * g _) = _
  ring

lemma iso_dual (f : Sensor.Observable I) (x : I → ℝ) {a : ℝ} (ha : 0 < a) :
    2 * f x - a * (∑ i, x i^2) ≤ f (isotropic a⁻¹ f) := by
  rw [iso_pair,Order.f_basis,mul_sum,mul_sum,←sum_sub_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  field_simp
  nlinarith only [sq_nonneg (a*x i - f ((Pi.basisFun ℝ I) i))]

variable {d d₀ d' : ℝ} (b : Site r) (hd₀ : 0 < d₀)

def largeCov (b : Site r) (hd₀ : 0 < d₀) (d' : ℝ) : Order.CovOp (Site r) :=
  Order.inv _ (anchored b d₀ hd₀) + isotropic (stiffness d')⁻¹

lemma large_var (d' : ℝ) (f : Sensor.Observable (Site r)) :
    f (largeCov b hd₀ d' f) =
    (anchor b d₀).dualVar f + f (isotropic (stiffness d')⁻¹ f) := by
  rw [largeCov,LinearMap.add_apply,map_add,Order.inv_eq]
  rfl

lemma large_sym (d' : ℝ) : Order.Sym (largeCov b hd₀ d') := by
  intro f g
  rw [largeCov,LinearMap.add_apply,LinearMap.add_apply,map_add,map_add,
    Order.inv_sym (anchored b d₀ hd₀) f g,iso_pair,iso_pair]
  simp only [mul_comm (g _) (f _)]

lemma large_pos (hd' : 0 < d') (f : Sensor.Observable (Site r)) :
    0 ≤ f (largeCov b hd₀ d' f) := by
  rw [large_var,iso_pair]
  refine add_nonneg (RealBox.dualVar_nonneg _ (anchored _ _ hd₀) _) ?_
  exact mul_nonneg (by unfold stiffness; positivity) <|
    sum_nonneg fun _ _ => mul_self_nonneg _

lemma large_law (hd' : 0 < d') :
    Order.Centred (Order.geom (largeCov b hd₀ d')) (largeCov b hd₀ d') :=
  Order.geom_law _ (large_sym b hd₀ d') (large_pos b hd₀ hd')

lemma large_dual (hd' : 0 < d') (f : Sensor.Observable (Site r)) (x y : Heights r) :
    2 * f (x+y) - ((anchor b d₀).q x + stiffness d' * (∑ i, (y i)^2)) ≤
      f (largeCov b hd₀ d' f) := by
  have ha := anchored b d₀ hd₀
  have hx := ((anchor b d₀).dualVar_isLUB ha f).1 ⟨x,rfl⟩
  rw [large_var,map_add,mul_add,add_sub_add_comm]
  exact add_le_add hx (iso_dual f y (by unfold stiffness; positivity))

def basePoint (h : s.Nonempty) (b : Site r) (x : Heights (r*n)) :=
  bar (harmonicGrid h x) b

def discrepancy (h : s.Nonempty) (x : Heights (r*n)) :=
  coarseMean s x - bar (n:=n) (harmonicGrid h x)

lemma region_same (hs : s.Nonempty) (x : Heights n) :
    regionMean s (extension hs x) = regionMean s x :=
  congrArg (fun a : ℝ => a/(s.card:ℝ)) (sum_congr rfl (exterior_value hs x))

lemma restricted_split (hs : s.Nonempty) (x : Heights (r*n)) :
    (∑ i, grad (extension hs (inCell i x))) ≤ grad (harmonicGrid hs x) := by
  have hr := restricted_energy (r:=r) (n:=n) (harmonicGrid hs x)
  change (∑ i, grad (inCell i (harmonicGrid hs x))) ≤ _ at hr
  simp_rw [harmonic_cell hs] at hr
  exact hr

lemma discrepancy_bound (hn : 0 < n) (hs : s.Nonempty) (hc : n^2 ≤ 2*s.card)
    (x : Heights (r*n)) :
    (∑ i, discrepancy hs x i ^ 2) ≤ 8 * grad (harmonicGrid hs x) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (restricted_split hs x)
    (by norm_num : (0:ℝ) ≤ 8))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  change (regionMean s (inCell i x) - fullMean (inCell i (harmonicGrid hs x)))^2 ≤ _
  rw [harmonic_cell,←region_same hs (inCell i x)]
  exact cell_average_cost hn hc _

lemma lift_identity (p : Site n) (hs : s.Nonempty) (x : Heights (r*n)) :
    let X := shiftOut b (bar (n:=n) (harmonicGrid hs x)) + discrepancy hs x
    let Y := fun i => localPart hs (inCell i x) +
      patchRead hs (shiftOut p (extension hs (inCell i x)))
    X = (fun i => coarseMean s x i - basePoint hs b x) ∧
    (∀ i j, X i + Y i j = x (slot i j) - basePoint hs b x) := by
  have hx : shiftOut b (bar (n:=n) (harmonicGrid hs x)) + discrepancy hs x =
      fun i => coarseMean s x i - basePoint hs b x := by
    ext i
    simp only [discrepancy,Pi.add_apply,Pi.sub_apply,shiftOut,basePoint]
    ring
  refine ⟨hx,?_⟩
  intro i j
  dsimp only
  rw [hx,Pi.add_apply,patch_eq,extension_fixes,region_same]
  change _ + (_ + ((inCell i x j-localPart hs (inCell i x) j) -
       regionMean s (inCell i x))) = _
  change (regionMean s (inCell i x) - _ + _) = inCell i x j - _
  ring

lemma lift_energy (p : Site n) (w : Site (r*n)) (hs : s.Nonempty)
    (hc : n^2 ≤ 2*s.card) (hs' : Cuts s) (hd₀ : 0 < d₀) (hd' : 0 < d')
    (hd : stiffness d₀ + 9 * stiffness d' ≤ stiffness d) (x : Heights (r*n)) :
    (anchor b d₀).q (shiftOut b (bar (n:=n) (harmonicGrid hs x))) +
    stiffness d' * (∑ i, discrepancy hs x i^2) +
    (∑ i, ((box n d 0 0 .D).q (localPart hs (inCell i x)) +
      (anchor p d').q (shiftOut p (extension hs (inCell i x))))) ≤
    (anchor w d).q x := by
  have hn : 0 < n := Nat.zero_lt_of_lt p.1.isLt
  have kp : 0 < stiffness d' := by unfold stiffness; positivity
  have k₀p : 0 < stiffness d₀ := by unfold stiffness; positivity
  simp only [shift_cost,local_cost hs hs',sum_add_distrib,←mul_sum]
  rw [anchor_base,cost_split hs hs' x]
  have h₁ := mul_le_mul_of_nonneg_left (sharp_block hn (r:=r) (harmonicGrid hs x)) k₀p.le
  have h₂ := mul_le_mul_of_nonneg_left (discrepancy_bound hn hs hc x) kp.le
  have h₃ := mul_le_mul_of_nonneg_left (restricted_split hs x) kp.le
  linarith only [h₁,h₂,h₃,sq_nonneg (x w),
    mul_le_mul_of_nonneg_right hd (grad_nonneg (harmonicGrid hs x))]

def loosen (d d₀ : ℝ) := 9*d*d₀/(d₀-d)
lemma loosen_ok (hd : 0 < d) (hdlt : d < d₀) :
    0 < loosen d d₀ ∧ stiffness d₀ + 9*stiffness (loosen d d₀) ≤ stiffness d := by
  have hp : 0 < d₀ := hd.trans hdlt
  have hq : 0 < d₀-d := sub_pos.mpr hdlt
  refine ⟨by unfold loosen; positivity, le_of_eq ?_⟩
  unfold stiffness loosen
  field_simp
  ring

end Debye.Grid

