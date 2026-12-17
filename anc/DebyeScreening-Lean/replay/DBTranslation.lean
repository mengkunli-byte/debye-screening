import DBFinite
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Topology
noncomputable section
namespace Debye

variable {μ : Law}

/-- Stationarity on the full cylinder σ-field, not merely finite-dimensional
distributions. This uses a generating π-system of measurable cylinders. -/
theorem EuclideanLaw.stationary [IsProbabilityMeasure μ] (h : EuclideanLaw μ) :
    OS.Stationary μ := by
  intro t
  let T : Plane → Plane := fun x => (x.1,x.2-t)
  have he : Function.Surjective T := by
    rintro ⟨x,y⟩
    exact ⟨(x,y+t),by simp [T]⟩
  have hi (x y : Plane) : sep (T x) (T y) = sep x y := by
    simp [sep,T]
  refine Measure.ext_of_generateFrom_of_iUnion (measurableCylinders fun _ : Test => ℝ)
    (fun _ => Set.univ) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (Set.iUnion_const _) (fun _ => univ_mem_measurableCylinders _)
    (fun _ => measure_ne_top _ _) ?_
  intro A hA
  obtain ⟨S,s,hs,rfl⟩ := (mem_measurableCylinders _).mp hA
  have hm : Measurable (S.restrict : OS.Screen → (S → ℝ)) :=
    Measurable.of_eval fun i => measurable_pi_apply i.1
  rw [cylinder, ← Measure.map_apply hm hs, ← Measure.map_apply hm hs,
    Measure.map_map hm (show Measurable (fun a : Sample => OS.shift t a.1) from (OS.measurable_shift t).comp measurable_fst),
    Measure.map_map hm measurable_fst]
  exact congrArg (fun ν : Measure (S → ℝ) => ν s)
    (h T he hi S inferInstance (fun i => i.1) (fun i => OS.up t i.1) (fun _ _ => rfl)).symm

def difference (f g : Test) : Test :=
  ⟨fun x => f.1 x - g.1 x, f.2.1.sub g.2.1, f.2.2.sub g.2.2⟩

theorem RealLinear.diff (hl : RealLinear μ) (f g : Test) :
    RealField (difference f g) =ᵐ[μ] RealField f - RealField g := by
  have hh := hl f g (difference f g) (-1) (fun x => by simp [difference,sub_eq_add_neg])
  filter_upwards [hh] with a ha
  simpa [RealField,sub_eq_add_neg] using ha

/-- Explicit common compact support is required for continuity of the L2
translation integral; no samplewise continuity of random distributions is used. -/
theorem translated_l2 (f : Test) (t : ℝ) :
    Tendsto (fun s => ∫ x, ((OS.up s f).1 x - (OS.up t f).1 x)^2)
      (𝓝 t) (𝓝 0) := by
  let S := Set.Icc (t - 1) (t + 1)
  have hn : S ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  let M (z : ℝ × Plane) : Plane := (z.2.1,z.2.2+z.1)
  let K := M '' (S ×ˢ tsupport f.1)
  have hK : IsCompact K :=
    (isCompact_Icc.prod f.2.2).image (show Continuous M by unfold M; fun_prop)
  let F (s : ℝ) (x : Plane) := ((OS.up s f).1 x - (OS.up t f).1 x)^2
  have hF : Continuous F.uncurry := by
    change Continuous (fun z : ℝ × Plane =>
      (f.1 (z.2.1,z.2.2-z.1) - f.1 (z.2.1,z.2.2-t))^2)
    have hc := f.2.1.continuous
    fun_prop
  have hh (s : ℝ) (x : Plane) (hs : s ∈ S) (hx : x ∉ K) : (OS.up s f).1 x = 0 := by
    by_contra h
    apply hx
    refine ⟨(s,(x.1,x.2-s)),⟨hs,subset_tsupport _ h⟩,?_⟩
    simp [M]
  have hc : ContinuousOn (fun s => ∫ x, F s x) S := by
    apply continuousOn_integral_of_compact_support hK hF.continuousOn
    intro s x hs hx
    simp [F,hh s x hs hx,hh t x (mem_of_mem_nhds hn) hx]
  simpa [F] using (hc.continuousAt hn).tendsto

theorem Susceptible.translated [IsProbabilityMeasure μ] (h : Susceptible μ)
    (hl : RealLinear μ) (f : Test) (t : ℝ) :
    TendstoInMeasure μ (fun s => RealField (OS.up s f)) (𝓝 t) (RealField (OS.up t f)) := by
  obtain ⟨C,_,hC⟩ := h
  apply tendstoInMeasure_iff_measureReal_norm.mpr
  intro ε hε
  have hε' := sq_pos_of_pos hε
  refine squeeze_zero (fun _ => measureReal_nonneg)
    (g := fun s => C * (∫ x, ((OS.up s f).1 x - (OS.up t f).1 x)^2) / ε^2) ?_ ?_
  · intro s
    let g := OS.up s f
    let u := OS.up t f
    let r := RealField g - RealField u
    have hi : Integrable (fun a => (r a)^2) μ :=
      (memLp_two_iff_integrable_sq ((hC g).1.sub (hC u).1).aestronglyMeasurable).mp ((hC g).1.sub (hC u).1)
    have eq : ∫ a, r a ^ 2 ∂μ = ∫ a, (RealField (difference g u) a)^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hl.diff g u] with a ha
      rw [ha]
    rw [le_div_iff₀ hε', mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _)) hε'.le)
      ((mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun a => sq_nonneg (r a)) hi (ε^2)).trans
          (eq.le.trans (hC (difference g u)).2.2))
    intro a ha
    change ε ≤ ‖r a‖ at ha
    change ε^2 ≤ r a ^ 2
    rw [Real.norm_eq_abs] at ha
    simpa using pow_le_pow_left₀ hε.le ha 2
  · simpa using ((translated_l2 f t).const_mul C).div_const (ε^2)

theorem tendstoInMeasure_vec {Ω I ι : Type} [MeasurableSpace Ω] {m : Measure Ω}
    [IsFiniteMeasure m] [Fintype I] {X : ι → Ω → I → ℝ} {Y : Ω → I → ℝ} {l : Filter ι}
    (h : ∀ i, TendstoInMeasure m (fun n a => X n a i) l (fun a => Y a i)) :
    TendstoInMeasure m X l Y := by
  apply tendstoInMeasure_iff_measureReal_dist.mpr
  intro ε hε
  let E (i : I) (n : ι) := {a | ε ≤ dist (X n a i) (Y a i)}
  refine squeeze_zero (fun _ => measureReal_nonneg)
    (g := fun n => ∑ i : I, m.real (E i n)) ?_ ?_
  · intro n
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (measureReal_biUnion_finset_le Finset.univ (fun i => E i n))
    intro a ha
    change ε ≤ dist (X n a) (Y a) at ha
    by_contra hn
    apply not_lt.mpr ha
    apply (dist_pi_lt_iff hε).mpr
    intro i
    exact lt_of_not_ge fun he =>
      hn (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,he⟩)
  · simpa [E] using tendsto_finsetSum Finset.univ
      (fun i _ => tendstoInMeasure_iff_measureReal_dist.mp (h i) ε hε)

theorem Susceptible.continuous_bracket [IsProbabilityMeasure μ] (h : Susceptible μ)
    (hl : RealLinear μ) (F : OS.Functional) (hF : OS.Cylinder F) :
    Continuous (fun t : ℝ => OS.bracket μ F (F ∘ OS.shift t)) := by
  have hm := hF.measurable
  obtain ⟨I,hI,f,p,_,hp,⟨C,hC⟩,he⟩ := hF
  let _ := Fintype.ofFinite I
  let X (s : ℝ) (a : Sample) (i : I) := a.1 (OS.up s (f i))
  have hb (v : OS.Screen) : ‖F v‖ ≤ C := by rw [he]; exact hC _
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_of_subseq_tendsto
  intro u hu
  have hv : TendstoInMeasure μ (X ∘ u) atTop (X t) :=
    tendstoInMeasure_vec fun i => (h.translated hl (f i) t).comp hu
  obtain ⟨v,_,hv⟩ := hv.exists_seq_tendsto_ae
  refine ⟨v, ?_⟩
  unfold OS.bracket
  refine tendsto_integral_of_dominated_convergence (fun _ => C*C) ?_
    (integrable_const _) ?_ ?_
  · intro n
    exact ((Complex.continuous_conj.measurable.comp (hm.comp (OS.measurable_reflect.comp measurable_fst))).mul
      (hm.comp ((OS.measurable_shift _).comp measurable_fst))).aestronglyMeasurable
  · intro n
    filter_upwards with a
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hb _) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (hb a.1))
  · filter_upwards [hv] with a ha
    simp only [Function.comp_apply,he]
    exact tendsto_const_nhds.mul ((hp.tendsto _).comp ha)

end Debye
