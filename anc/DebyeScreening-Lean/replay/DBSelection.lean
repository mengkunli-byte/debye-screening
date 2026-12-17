import DBClipping
import DBVertexTransfer
import DBWeight

/-!
# A common marked limit without assuming existence or determination by moments

A projective subsequential limit is taken on the *entire* field-and-mark
space. Squared moments control convergence on that subnet. Only then is
the independently proved angular comparison used to identify every signed
vertex moment on the full filter, simultaneously for all three walls.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Debye

variable {α : Type} {l : Filter α} {v : α → Law} {μ : Law} {b : Wall}
variable [∀ i, IsProbabilityMeasure (v i)] [IsProbabilityMeasure μ]

theorem JointAlong.mixed [l.NeBot] (h : JointAlong l v μ b)
    (hu : UniformVertexExp v l) : MixedLimit l v μ b := by
  intro n k c f s w hf
  let G := fun y : View.Raw n k =>
    phase (∑ i, c i * y.1 i) * ∏ i, signed (y.2 i) (s i)
  have hg : Continuous G := by
    have H (i : Fin k) : Continuous (fun y : View.Raw n k => signed (y.2 i) (s i)) := by
      cases s i <;> simp only [signed] <;> simp <;> fun_prop
    exact (show Continuous phase by unfold phase; fun_prop).comp
      (show Continuous (fun y : View.Raw n k => ∑ i, c i * y.1 i) from by fun_prop)
      |>.mul (continuous_finsetProd _ (fun i _ => H i))
  have hb : ExpMark.Budget v l (fun a => ‖G (finiteView f w a)‖^2) := by
    refine (ExpMark.exp_total hu w 2 zero_lt_two).dom
      ((hg.measurable.comp (measurable_view f w)).norm.pow_const 2) ?_
    intro a
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),show Real.exp (2 * totalMark w a) = Real.exp (totalMark w a)^2 from by rw [two_mul,Real.exp_add,sq]] 
    change ‖phase _ * vertexProd s w a‖^2 ≤ _
    rw [norm_mul,Grid.phase_norm,one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (vertexProd_abs s w a) _
  exact (h.square_integrable f w hf G hg hb).2

def CoordReal (v : α → Law) (l : Filter α) : Prop :=
  ∀ f : Test, ExpMark.Budget v l (fun a => ‖a.1 f‖)

omit [∀ i, IsProbabilityMeasure (v i)] in
theorem array_bound (hr : CoordReal v l) (hu : UniformVertexExp v l) :
    Extension.CoordBound l (fun i => (v i).map Extension.encode) := by
  intro i
  have hb : ExpMark.Budget v l (fun a => ‖Extension.encode a i‖) := by
    rcases i with f|w|w
    · exact hr f
    · refine ExpMark.Budget.dom (hu w 1 zero_lt_one)
        (measurable_pi_apply _ |>.comp Extension.encode_meas |>.norm) ?_
      intro a
      rw [norm_norm,one_mul]
      exact (Complex.abs_re_le_norm (a.2 w)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    · refine ExpMark.Budget.dom (hu w 1 zero_lt_one)
        (measurable_pi_apply _ |>.comp Extension.encode_meas |>.norm) ?_
      intro a
      rw [norm_norm,one_mul]
      exact (Complex.abs_im_le_norm (a.2 w)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  obtain ⟨C,hC⟩ := hb
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top,?_⟩
  filter_upwards [hC] with j hj
  rw [lintegral_map (by fun_prop) Extension.encode_meas]
  exact (ofReal_integral_eq_lintegral_ofReal hj.1
    (ae_of_all _ fun _ => norm_nonneg _)).symm.le.trans (ENNReal.ofReal_le_ofReal hj.2)

omit [∀ i, IsProbabilityMeasure (v i)] in
theorem UniformVertexExp.mono (hu : UniformVertexExp v l) {l' : Filter α}
    (hl : l' ≤ l) : UniformVertexExp v l' := by
  intro w t ht
  obtain ⟨C,hC⟩ := hu w t ht
  exact ⟨C,hC.filter_mono hl⟩

theorem select_law (u : Ultrafilter α) (hl : (u : Filter α) ≤ l)
    (hr : CoordReal v l) (hu : UniformVertexExp v l) :
    ∃ μ : Law, IsProbabilityMeasure μ ∧ HasVertexExp μ ∧
      JointAlong u v μ .D ∧ MixedLimit u v μ .D := by
  have hb : Extension.CoordBound u (fun i => (v i).map Extension.encode) := by
    intro i
    obtain ⟨C,hC,h⟩ := array_bound hr hu i
    exact ⟨C,hC,h.filter_mono hl⟩
  obtain ⟨μ,hμ,h⟩ := Extension.law_limit u v hb
  exact ⟨μ,hμ,h.hasExp (hu.mono hl),h,h.mixed (hu.mono hl)⟩

variable {d z : ℝ} {ν : Family} {Z : Partitions}

theorem Marks.Data.selection (hd : Marks.Data ν) (hf : finiteFamily d z ν Z)
    (hr : CoordReal (ν .D) Square.exhaust)
    (hu : UniformVertexExp (ν .D) Square.exhaust)
    (u : Ultrafilter Square) (hl : (u : Filter Square) ≤ Square.exhaust) :
    ∃ μ : Law, IsProbabilityMeasure μ ∧ HasVertexExp μ ∧
      JointAlong u (ν .D) μ .D ∧ MixedLimit u (ν .D) μ .D ∧
      ∀ b, VertexMoments (ν b) μ := by
  have hp : ∀ b q, IsProbabilityMeasure (ν b q) := hf.probability
  obtain ⟨μ,hμ,he,hj,hm⟩ := select_law u hl hr hu
  refine ⟨μ,hμ,he,hj,hm,?_⟩
  intro b k s w
  obtain ⟨c,hc⟩ := hd.signed_limit s w hf
  have heq := tendsto_nhds_unique ((hc .D).mono_left hl) (hm.marks s w)
  exact ⟨he.moment s w,fun q => hd.moment s w q b,heq ▸ hc b⟩

end Debye
