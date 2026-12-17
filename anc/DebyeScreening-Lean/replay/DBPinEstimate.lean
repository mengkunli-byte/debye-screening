import DBPinPopulation
import DBPinNearest
import DBRatioOrac
import DBSamplePerm

/-! An explicit estimator from any nonempty ordered sample. Its angular
risk is independent of the selected reference coordinate for the
Neumann law. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid.Pool
open RealBox Shell Pins SquareBlock Sampling
variable {n k m l : ℕ} {d z bK C A : ℝ} (P : Pool m n k)

def estimate (w : Fin l → Fin k) (x : Heights m) : ℝ :=
  nearest ((∑ j,P.read (w j) x) / l)

lemma seen_ne (i : Fin k) : (P.seen i).Nonempty := by
  exact ⟨(P.box i).put (P.row,P.row),mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩

lemma estimate_meas (w : Fin l → Fin k) : Measurable (P.estimate w) := by
  refine nearest_meas.comp ((Finset.measurable_fun_sum _ ?_).div_const _)
  intro i _
  exact (P.box _).probe_meas _

lemma estimate_seen (w : Fin l → Fin k) {H : Finset (Site m)}
    (hw : ∀ j,P.seen (w j) ⊆ H) (x y : Heights m) (he : ∀ i ∈ H,x i=y i) :
    P.estimate w x = P.estimate w y := by
  apply congrArg nearest
  apply congrArg (· / (l:ℝ))
  exact sum_congr rfl fun j _ =>
    (P.box _).probe_strip _ x y (fun i hi => he i (hw j hi))

lemma estimate_period (w : Fin l → Fin k) (hl : 0 < l) (x : Heights m) (j : ℤ) :
    P.estimate w (fun i => x i+2*Real.pi*j) = P.estimate w x + 2*Real.pi*j := by
  rw [estimate,estimate,←nearest_add]
  congr 1
  simp only [read,probe_add,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  field_simp

lemma estimate_bound (w : Fin l → Fin k) (hl : 0 < l) (x : Heights m) :
    (fullMean x - P.estimate w x)^2 ≤
      512 * ((1-Real.cos (fullMean x)) + (P.pop x)^2 + (delta P.shift w x)^12) := by
  have he : P.estimate w x = nearest (fullMean x + P.pop x + delta P.shift w x) := by
    rw [estimate]
    congr 1
    have hk := P.large
    simp only [delta,pop,shift,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    field_simp
    ring
  rw [he]
  exact nearest_bound _ _ _

lemma shift_meas (i : Fin k) : Measurable (P.shift i) :=
  ((P.box i).probe_meas P.row).sub (by unfold fullMean;fun_prop)

lemma shift_moment (p : Site m) (hd : 0 < d) (ha : 0 ≤ rowAct d z bK n)
    (hc : 0 ≤ C) (h : SLoss d z bK C) (hn : 16 ≤ n) (i : Fin k) :
    Moment12 (freeLaw p d (rowAct d z bK n)) (P.shift i) (segmentPrice d C) :=
  (P.box i).segment12 P.row p hd ha hc h hn

lemma learn (p : Site m) (hd : 0 < d) (ha : 0 ≤ rowAct d z bK n)
    (hc : 0 ≤ C) (h : SLoss d z bK C) (hn : 16 ≤ n)
    (w : Fin l → Fin k) (hl : 0 < l) :
    Integrable (fun x => (fullMean x-P.estimate w x)^2) (freeLaw p d (rowAct d z bK n)) ∧
    (∫ x,(fullMean x-P.estimate w x)^2 ∂freeLaw p d (rowAct d z bK n)) ≤
      512 * ((C/(k:ℝ) + (2/stiffness d + 2*C)/k) +
        ∫ x,(delta P.shift w x)^12 ∂freeLaw p d (rowAct d z bK n)) := by
  let μ := freeLaw p d (rowAct d z bK n)
  obtain ⟨i₁,h₁⟩ := P.angle_risk p hd hc h hn
  obtain ⟨i₂,h₂⟩ := P.pop_risk p hd ha hc h hn
  have : Nonempty (Fin k) := ⟨⟨0,P.large⟩⟩
  have := freeLaw_prob p hd (rowAct d z bK n)
  have i₃ := delta_int P.shift P.shift_meas
    (fun i => (P.shift_moment p hd ha hc h hn i).1) w
  have ih := ((i₁.add i₂).add i₃).const_mul 512
  have hi : Integrable (fun x => (fullMean x-P.estimate w x)^2) μ := by
    have hf : Measurable (fullMean (n:=m)) := by unfold fullMean; fun_prop
    refine ih.mono' ((hf.sub (P.estimate_meas w)).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact P.estimate_bound w hl x
  refine ⟨hi,(integral_mono hi ih (P.estimate_bound w hl)).trans ?_⟩
  rw [integral_const_mul]
  unfold μ
  rw [integral_add' (i₁.add i₂) i₃,integral_add' i₁ i₂]
  gcongr

end Debye.Grid.Pool
