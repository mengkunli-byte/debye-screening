import DBTwistActivate

/-! Transport all marked moments through a reindexing. Exact absolute
exponential bounds justify the two independent complex perturbations. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye
open Twisting
def MarkTransport (W : Weight → Weight) (μ ν : Law) : Prop :=
  ∀ {k : ℕ} (s : Fin k → Bool) (w : Fin k → Weight),
    (∫ a, vertexProd s w a ∂μ) = ∫ a, vertexProd s (fun i => W (w i)) a ∂ν

namespace MarkTransport
def relabel (W : Weight → Weight) (a : Sample) : Sample :=
  (a.1,fun w => a.2 (W w))

variable {μ ν : Law} {W : Weight → Weight} {P : Sample → ℂ} {k : ℕ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma poly (W : Weight → Weight) (hp : MarkPoly P) :
    MarkPoly (fun a => P (relabel W a)) := by
  induction hp with
  | basis s w => exact .basis s (fun i => W (w i))
  | scale z _ ih => exact .scale z ih
  | add _ _ h₁ h₂ => exact .add h₁ h₂

lemma expect (h : MarkTransport W μ ν) (he : HasVertexExp μ) (he' : HasVertexExp ν)
    (hp : MarkPoly P) :
    (∫ a, P a ∂μ) = ∫ a, P (relabel W a) ∂ν := by
  induction hp with
  | basis s w => exact h s w
  | scale z _ ih => simp_rw [integral_const_mul,ih]
  | add hp hq ih ik =>
    rw [integral_add (hp.integrable he) (hq.integrable he),
      integral_add ((poly W hp).integrable he') ((poly W hq).integrable he'),ih,ik]

lemma twist_eq_integral (h : MarkTransport W μ ν) (he : HasVertexExp μ) (he' : HasVertexExp ν)
    (z : ℝ) (p m : Weight) (s : Fin k → Bool) (w : Fin k → Weight) :
    (∫ a,kernel z p m w s a ∂μ) =
      ∫ a,kernel z (W p) (W m) (fun i => W (w i)) s a ∂ν := by
  have hl := Twisting.conv z p m w s he (measurable_const (a:=(1:ℂ))) (fun _ => norm_one)
  have hr := Twisting.conv z (W p) (W m) (fun i => W (w i)) s he'
    (measurable_const (a:=(1:ℂ))) (fun _ => norm_one)
  simp only [one_mul] at hl hr
  refine tendsto_nhds_unique (hl.congr ?_) hr
  exact fun n => h.expect he he' (approx_poly z p m w s n)

lemma exp_prod (h : MarkTransport W μ ν) (he : HasVertexExp μ) (he' : HasVertexExp ν)
    (z : ℝ) (p : Weight) (s : Fin k → Bool) (w : Fin k → Weight) :
    (∫ a, (Real.exp (perturbVertex z p a) : ℂ)*vertexProd s w a ∂μ) =
      ∫ a, (Real.exp (perturbVertex z (W p) a) : ℂ)*vertexProd s (fun i => W (w i)) a ∂ν := by
  simpa only [kernel,twist_eq,Complex.ofReal_exp] using
    h.twist_eq_integral he he' z p p s w

lemma tilted (h : MarkTransport W μ ν) (he : HasVertexExp μ) (he' : HasVertexExp ν)
    (z : ℝ) (p : Weight) :
    MarkTransport W (μ.tilted (perturbVertex z p)) (ν.tilted (perturbVertex z (W p))) := by
  intro k s w
  have hz := h.exp_prod he he' z p (k:=0) Fin.elim0 Fin.elim0
  simp only [vertexProd,Finset.univ_eq_empty,Finset.prod_empty,mul_one,
    integral_complex_ofReal,Complex.ofReal_inj] at hz
  rw [tilt_expect,tilt_expect,h.exp_prod he he',hz]

end MarkTransport
end Debye
