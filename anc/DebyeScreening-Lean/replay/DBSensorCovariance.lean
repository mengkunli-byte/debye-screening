import DBSensorProduct
import DBSensorLift
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid
open Shell Sensor
variable {n r : ℕ} {s : Finset (Site n)}

def pivot (hs : s.Nonempty) (b : Site r) : Observable (Site (r*n)) :=
  (Sensor.avg (weights univ)).comp ((inCell b).comp (harmonicGrid hs))

lemma pivot_value (hs : s.Nonempty) (b : Site r) (x : Heights (r*n)) :
    pivot hs b x = basePoint hs b x := by
  rw [pivot,LinearMap.comp_apply,weights_read,regionMean,card_univ,site_card,Nat.cast_pow]
  rfl

def readTap (r n : ℕ) : Site r × Site n ↪ Site (r*n) := (slotEquiv r n).toEmbedding

def baseline (s : Finset (Site n)) (v : Heights r) :=
  Order.ext (readTap r n) (fun a => v a.1 * weights s a.2)

lemma baseline_value (s : Finset (Site n)) (v : Heights r) (x : Heights (r*n)) :
    fieldSum (baseline s v) x = RealBox.source v (coarseMean s x) := by
  rw [fieldSum,RealBox.source_apply,slot_sum (r:=r) (n:=n)]
  refine sum_congr rfl fun i _ => ?_
  unfold coarseMean
  rw [←weights_read]
  change _ = v i * RealBox.source (weights s) (fun p => x (slot i p))
  rw [RealBox.source_apply,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have he : baseline s v (slot i j) = v i * weights s j :=
    Order.ext_in (readTap r n) (fun a => v a.1 * weights s a.2) (i,j)
  rw [he,mul_assoc]

lemma baseline_total (hs : s.Nonempty) (v : Heights r) :
    ∑ i, baseline s v i = ∑ i, v i := by
  have h := baseline_value s v (fun _ => 1)
  have hn : (s.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr hs)).ne'
  simpa [fieldSum,RealBox.source_apply,coarseMean,regionMean,hn] using h

lemma baseline_shift (hs : s.Nonempty) (v : Heights r) (x : Heights (r*n))
    (c : ℝ) : fieldSum (baseline s v) (fun i => x i-c) =
    RealBox.source v (fun i => coarseMean s x i - c) := by
  have hn : (s.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr hs)).ne'
  rw [baseline_value]
  apply congrArg (RealBox.source v)
  funext i
  rw [coarseMean,regionMean,sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ hn]
  rfl

def coarseLift (hs : s.Nonempty) (b : Site r) (x : Heights (r*n)) :=
  shiftOut b (bar (n:=n) (harmonicGrid hs x)) + discrepancy hs x

def localLift (hs : s.Nonempty) (p : Site n) (x : Heights (r*n)) (i : Site r) :=
  localPart hs (inCell i x) + patchRead hs (shiftOut p (extension hs (inCell i x)))

lemma code_equality (hs : s.Nonempty) (b : Site r) (p : Site n)
    (v : Heights r) (x : Heights (r*n)) :
    fineCode (readTap r n) (baseline s v) (pivot hs b) x =
      produce (centre (RealBox.source v)) wing (coarseLift hs b x,localLift hs p x) := by
  apply unpack_inj
  rw [unpack_fine,unpack_produce,pivot_value,baseline_shift hs]
  obtain ⟨hx,hy⟩ := lift_identity b p hs x
  exact Prod.ext (congrArg (RealBox.source v) hx.symm) (funext fun i => funext fun j => (hy i j).symm)

variable {d d₀ d' : ℝ}

theorem true_lift (hs : s.Nonempty) (hc : n^2 ≤ 2*s.card) (hs' : Cuts s)
    (b : Site r) (p : Site n) (w : Site (r*n)) (v : Heights r)
    (hd : 0 < d) (hd₀ : 0 < d₀) (hd' : 0 < d')
    (hΔ : stiffness d₀ + 9 * stiffness d' ≤ stiffness d) :
    LiftOrder (anchor w d) (RealBox.source v) (readTap r n) (baseline s v) (pivot hs b)
      (largeCov b hd₀ d') (patchCov p hs hd hd') := by
  intro f x
  have hu := lift_energy b p w hs hc hs' hd₀ hd' hΔ x
  refine le_trans (sub_le_sub_left hu _) ?_
  rw [code_equality hs b p, joint_quad]
  unfold produce
  rw [map_add,map_sum,mul_add,mul_sum]
  rw [add_sub_add_comm]
  apply add_le_add
  · exact large_dual b hd₀ hd' (f.comp (centre (RealBox.source v)))
      (shiftOut b (bar (n:=n) (harmonicGrid hs x))) (discrepancy hs x)
  · rw [←sum_sub_distrib]
    exact sum_le_sum fun i _ =>
      patch_dual p hs hd hd' (f.comp (wing i)) (localPart hs (inCell i x))
        (shiftOut p (extension hs (inCell i x)))

end Debye.Grid

