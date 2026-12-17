import DBDilation
import DBBulkLaw

/-! Degree bookkeeping for signed marks uses identities on the lattice,
then the two actual moment limits. No pathwise linearity of a simultaneous
version of all uncountably many vertices is required. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Debye

def HomogeneousMarks (μ : Law) : Prop :=
  ∀ (k : ℕ) (s : Fin k → Bool) (w v : Fin k → Weight) (t : ℝ),
    (∀ i y, v i y = t • w i y) →
    (∫ a, vertexProd s v a ∂μ) = (t:ℂ)^k * (∫ a, vertexProd s w a ∂μ)

theorem Grid.dirichlet_homogeneous (d z bK : ℝ) (Q : Square) (j : ℕ) :
    HomogeneousMarks (dirichlet d z bK Q j) := by
  intro k s w v t hv
  rw [dirichlet,integral_map (sample_measurable ..).aemeasurable
    (measurable_vertexProd s v).aestronglyMeasurable,
    integral_map (sample_measurable ..).aemeasurable (measurable_vertexProd s w).aestronglyMeasurable,
    ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have he (i : Fin k) :
      mark Q.center (mesh j) d bK x (v i) =
        (t:ℂ) * mark Q.center (mesh j) d bK x (w i) := by
    rw [mark,mark,mul_sum]
    refine sum_congr rfl fun l _ => ?_
    simp only [hv,Complex.real_smul,integral_const_mul,mul_assoc]
    ring
  have ht (u : Bool) : signed (t:ℂ) u = (t:ℂ) := by cases u <;> simp [signed]
  simp only [vertexProd,sample,he,signed_mul,ht,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin]

variable {α : Type} {l : Filter α} {v : α → Law} {μ : Law}

theorem MarkLimit.homogeneous [l.NeBot] (hl : MarkLimit l v μ)
    (h : ∀ i,HomogeneousMarks (v i)) : HomogeneousMarks μ := by
  intro k s w u t hu
  exact tendsto_nhds_unique (hl s u) (((hl s w).const_mul ((t:ℂ)^k)).congr
    (fun i => (h i k s w u t hu).symm))

theorem homogeneous_of_mesh {d z bK : ℝ} {ν : Square → Law}
    (hn : MarkMesh d z bK ν) (hv : VertexMoments ν μ) : HomogeneousMarks μ :=
  MarkLimit.homogeneous hv.marks fun q => MarkLimit.homogeneous (hn q)
    (Grid.dirichlet_homogeneous d z bK q)

theorem HomogeneousMarks.cov (h : HomogeneousMarks μ)
    {i j : ℕ} (s : Fin i → Bool) (t : Fin j → Bool) (w v : Fin i → Weight)
    (u b : Fin j → Weight) (r : ℝ) (hw : ∀ i y, v i y = r • w i y)
    (hu : ∀ i y, b i y = r • u i y) :
    ccov μ (vertexProd s v) (vertexProd t b) =
      (r:ℂ)^(i+j)*ccov μ (vertexProd s w) (vertexProd t u) := by
  have ha (k : Fin (i+j)) (y : Plane) :
      (Fin.append v b k) y = r • (Fin.append w u k) y := by
    induction k using Fin.addCases with
    | left l => simp [hw]
    | right l => simp [hu]
  simp only [ccov,←vertexProd_append,h _ _ _ _ _ ha,h _ _ _ _ _ hw,h _ _ _ _ _ hu,pow_add]
  ring

namespace Dilation
variable (r : ℝ) (hr : 0 < r) (d : ℝ)
theorem mark_cov {i j : ℕ} (s : Fin i → Bool) (t : Fin j → Bool)
    (w : Fin i → Weight) (u : Fin j → Weight)
    (h : HomogeneousMarks μ) :
    ‖ccov (μ.map (map r hr d)) (vertexProd s w) (vertexProd t u)‖ =
    (r^(d-2))^(i+j)*‖ccov μ (vertexProd s (unscaled r hr ∘ w))
      (vertexProd t (unscaled r hr ∘ u))‖ := by
  have hf := (measurable_map r hr d).aemeasurable (μ:=μ)
  have hw := measurable_vertexProd s w
  have hu := measurable_vertexProd t u
  unfold ccov
  rw [integral_map hf (show Measurable (fun a => vertexProd s w a * vertexProd t u a) from hw.mul hu).aestronglyMeasurable,integral_map hf hw.aestronglyMeasurable,
    integral_map hf hu.aestronglyMeasurable]
  change ‖ccov μ (vertexProd s (weight r hr d ∘ w)) (vertexProd t (weight r hr d ∘ u))‖ = _
  rw [h.cov s t (unscaled r hr ∘ w) _ (unscaled r hr ∘ u) _ (r^(d-2))
    (fun _ _ => rfl) (fun _ _ => rfl),norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hr _)]
  rfl

end Dilation
end Debye
