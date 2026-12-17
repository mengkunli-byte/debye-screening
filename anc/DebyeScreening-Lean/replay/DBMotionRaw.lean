import DBMotion
import DBMarkTransport
import DBPlasmaMoment
import DBAngleProfile

/-! Planar neutral densities intertwine arbitrary motions. Restricting the
weight, not the field sample, avoids any covariance model on a rotated box. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.Motion
open Grid Contour Plasma

def mask (q : Square) (w : Weight) : Weight where
  toFun x := q.inside.indicator w x
  bdd := by
    obtain ⟨C,hC⟩ := w.bdd
    refine ⟨C,fun x => ?_⟩
    by_cases hx : x ∈ q.inside
    · rw [indicator_of_mem hx]; exact hC _
    · rw [indicator_of_notMem hx,norm_zero]; exact (norm_nonneg _).trans (hC x)
  meas := w.meas.indicator (isOpen_lt (by fun_prop) continuous_const : IsOpen q.inside).measurableSet
  compact := by
    apply HasCompactSupport.of_support_subset_isCompact w.compact
    intro x hx
    apply subset_tsupport
    change w x ≠ 0
    intro h
    apply hx
    simp [Set.indicator,h]

lemma weight_ext {u v : Weight} (h : ∀ x, u x = v x) : u = v := by
  cases u; cases v; congr 1; exact funext h

lemma mask_apply (q : Square) (w : Weight) (x : Plane) :
    mask q w x = q.inside.indicator w x := rfl

lemma mask_eq {q : Square} {w : Weight} (hw : ∀ x ∉ q.inside, w x = 0) :
    mask q w = w := by
  apply weight_ext
  intro x
  rw [mask_apply]
  by_cases hx : x ∈ q.inside
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx,hw x hx]

lemma mask_window (q : Square) : mask q q.window = q.window :=
  mask_eq (fun _ hx => indicator_of_notMem hx (fun _ => (1 : ℂ)))

variable {d z : ℝ} {q Q : Square} {μ ν : Law} {k : ℕ}

lemma formula (h : FiniteLaw d 0 .P q μ 1) (hd : 0 < d) (hd1 : d < 1)
    (s : Fin k → Bool) (w : Fin k → Weight) (hs : ∑ i, charge (s i) = 0) :
    (∫ a,vertexProd s w a ∂μ) =
      ∫ y,markedWeight s (fun i => mask q (w i)) y * (gas d s y : ℂ) := by
  obtain ⟨Ω,m,ρ,X,V,hg,hv,rfl⟩ := Angular.expose h
  rw [moments_neutral hg hv hd hd1 s w hs]
  have hc : cores q 0 k = volume.restrict (univ.pi fun _ : Fin k => q.inside) := by
    simp only [volume_pi,Measure.restrict_pi_pi,cores,Square.core,Square.inside,add_zero]
  rw [hc]
  have hm : MeasurableSet q.inside :=
    (isOpen_lt (by fun_prop) continuous_const : IsOpen q.inside).measurableSet
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s:=univ.pi fun _ : Fin k => q.inside) (f:=fun y =>
      markedWeight s (fun i => mask q (w i)) y * (gas d s y : ℂ)) ?_]
  · refine setIntegral_congr_fun (MeasurableSet.univ_pi (fun _ => hm)) ?_
    intro y hy
    dsimp only
    congr 1
    unfold markedWeight
    apply Finset.prod_congr rfl
    intro i _
    rw [mask_apply,indicator_of_mem (mem_univ_pi.mp hy i)]
  · intro y hy
    rw [mem_univ_pi,not_forall] at hy
    obtain ⟨i,hi⟩ := hy
    refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) ?_) _
    simp [mask_apply,indicator_of_notMem hi,signed]

variable (T : Motion)

lemma raw_transport (h : FiniteLaw d 0 .P q μ 1) (j : FiniteLaw d 0 .P Q ν 1)
    (hd : 0 < d) (hd1 : d < 1) (hQ : ∀ x, T x ∈ q.inside → x ∈ Q.inside) :
    MarkTransport (fun w => T.pullW (mask q w)) μ ν := by
  intro k s w
  by_cases hs : ∑ i, charge (s i) = 0
  · rw [formula h hd hd1 s w hs,formula j hd hd1 _ _ hs]
    have ht (w : Weight) : mask Q (T.pullW (mask q w)) = T.pullW (mask q w) :=
      mask_eq (fun x hx => indicator_of_notMem (mt (hQ x) hx) _)
    have hp := measurePreserving_pi (fun _ : Fin k => volume) (fun _ : Fin k => volume)
       (fun _ => T.vol_preserving)
    rw [volume_pi,← hp.integral_comp (Homeomorph.piCongrRight (fun _ : Fin k => T.homeo)).measurableEmbedding
      (fun y => markedWeight s (fun i => mask q (w i)) y * (gas d s y : ℂ))]
    apply integral_congr_ae
    filter_upwards with y
    change markedWeight s (fun i => mask q (w i)) (fun i => T (y i)) * (gas d s (fun i => T (y i)) : ℂ) = _
    simp only [ht,gas,show ∀ x y, sep (T.L x + T.v) (T.L y + T.v) = sep x y from T.sep_eq,markedWeight,pullW_apply]
  · obtain ⟨Ω,m,ρ,X,V,hg,hv,rfl⟩ := Angular.expose h
    obtain ⟨Ψ,n,τ,Y,W,hh,hy,rfl⟩ := Angular.expose j
    rw [moments_off hg hv hd hd1 s w hs,moments_off hh hy hd hd1 _ _ hs]

end Debye.Motion
