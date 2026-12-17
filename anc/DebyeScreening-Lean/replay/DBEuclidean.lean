import DBMotionSource
import DBLevy

/-! Euclidean invariance in every finite tuple of real tests. -/
open MeasureTheory
noncomputable section
namespace Debye
variable {d z : ℝ} {ν : Family} {Z : Partitions} {μ : Law} [IsProbabilityMeasure μ]

theorem finiteFamily.euclidean (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1)
    (hz : 0 < z) (hc : Marks.Data ν) (he : HasVertexExp μ)
    (hu : UniformVertexExp (ν .D) Square.exhaust)
    (hP : VertexMoments (ν .P) μ) (hD : VertexMoments (ν .D) μ)
    (hm : MixedLimit Square.exhaust (ν .D) μ .D)
    (hχ : Susceptible μ) (hl : RealLinear μ) : EuclideanLaw μ := by
  classical
  intro T hs ht I hI f g hfg
  obtain ⟨A,hA⟩ := Motion.rigid T hs ht
  let := Fintype.ofFinite I
  let e := Fintype.equivFin I
  apply Measure.ext_of_charFunDual
  funext L
  let c (i : Fin (Fintype.card I)) := L (Pi.single (e.symm i) 1)
  have hL (y : I → ℝ) : L y = ∑ i, c i * y (e.symm i) := by
    rw [← e.sum_comp (fun i => c i * y (e.symm i))]
    calc
      L y = L (∑ i, Pi.single i (y i)) := by rw [Finset.univ_sum_single]
      _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hs : Pi.single i (y i) = y i • (Pi.single i 1 : I → ℝ) := by
          rw [← Pi.single_smul,smul_eq_mul,mul_one]
        rw [hs,map_smul,smul_eq_mul,mul_comm]
        simp [c]
  have hchar (u : I → Test) :
      charFunDual (μ.map (fun a i => a.1 (u i))) L =
        Motion.charAt μ (Contour.comb c (u ∘ e.symm)) := by
    have hm' : Measurable (fun a : Sample => fun i => a.1 (u i)) :=
      measurable_pi_iff.mpr (fun i => measurable_eval (u i))
    rw [charFunDual_apply,integral_map hm'.aemeasurable
      (show Continuous (fun v => Complex.exp ((L v : ℂ) * Complex.I)) by fun_prop).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hl.combo c (u ∘ e.symm)] with a ha
    dsimp only [phase]
    rw [hL,ha,mul_comm]
    rfl
  rw [hchar,hchar,A.char_invariant hf hd hd1 hz hc he hu hP hD hm hχ hl]
  apply congrArg (Motion.charAt μ)
  apply Subtype.ext
  ext x
  simp only [Motion.pull_apply,Contour.comb,Contour.combfn,Function.comp_apply,hA,hfg]

end Debye
#print axioms Debye.finiteFamily.euclidean
