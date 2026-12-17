import DBVertexTransfer
import DBTiltBridge
/-! # Separate signed linearity of limiting connected covariances

This is not an algebraic assumption on the arbitrary sample space.
It follows from the literal cell integrals and the two successive limits. -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.Pair

def cov (μ : Law) (s t : Bool) (w u : Weight) : ℂ := ccov μ (Vertex w s) (Vertex u t)

lemma swap (μ : Law) (s t : Bool) (w u : Weight) :
    cov μ s t w u = cov μ t s u w := by
  simp only [cov, ccov, mul_comm]

def Linear (μ : Law) : Prop :=
  ∀ (s t : Bool) {ι : Type} [Fintype ι] (a : ι → ℂ) (w : ι → Weight) (v u : Weight),
    (∀ x, v x = ∑ i, a i * w i x) →
      cov μ s t v u = ∑ i, signed (a i) s * cov μ s t (w i) u

lemma vertex_one (s : Bool) (w : Weight) :
    vertexProd (k := 1) (fun _ => s) (fun _ => w) = Vertex w s := by
  funext a
  simp [vertexProd, Vertex]

lemma meas (w : Weight) (s : Bool) : Measurable (Vertex w s) := by
  simpa only [vertex_one] using measurable_vertexProd (k := 1) (fun _ => s) (fun _ => w)

private lemma linear_sample {n : ℕ} (ρ : Measure (Grid.Heights n)) [IsProbabilityMeasure ρ]
    (o : Plane) (a d bK : ℝ) : Linear (ρ.map (Grid.sample o a d bK)) := by
  let f := Grid.sample (n := n) o a d bK
  let μ := ρ.map f
  have he : HasVertexExp μ := Grid.exp_at_mesh n o a d bK
  have hi (w : Weight) (s : Bool) : Integrable (Vertex w s) μ := by
    simpa only [vertex_one] using he.moment (k := 1) (fun _ => s) (fun _ => w)
  have hp (w u : Weight) (s t : Bool) :
      Integrable (fun x => Vertex w s x * Vertex u t x) μ := by
    rw [← vertex_one s w, ← vertex_one t u]
    simp only [← vertexProd_append]
    exact he.moment _ _
  intro s t ι _ b w v u hv
  have mark (x : Grid.Heights n) : Grid.mark o a d bK x v =
      ∑ i, b i * Grid.mark o a d bK x (w i) := by
    unfold Grid.mark
    simp only [hv, mul_sum]
    rw [sum_comm (s := univ (α := ι))]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ (fun i _ => (Grid.cell_int o a (w i) j).const_mul (b i)),
      sum_mul, Finset.smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, mul_smul_comm, mul_assoc]
  have hva : Vertex v s =ᵐ[μ] (fun x => ∑ i, signed (b i) s * Vertex (w i) s x) := by
    refine (ae_map_iff (μ := ρ) (Grid.sample_measurable o a d bK).aemeasurable
      (measurableSet_eq_fun (meas v s) (Finset.measurable_fun_sum _ fun i _ =>
        measurable_const.mul (meas (w i) s)))).2 ?_
    exact Eventually.of_forall fun x => by
      simp only [Vertex, Grid.sample, mark x, Pi.mul_apply, Grid.signed_sum, Grid.signed_mul]
  unfold cov ccov
  have ha : (fun x => Vertex v s x * Vertex u t x) =ᵐ[μ]
      (fun x => ∑ i, signed (b i) s * (Vertex (w i) s x * Vertex u t x)) := by
    filter_upwards [hva] with x hx
    simp only [hx, sum_mul, mul_assoc]
  rw [integral_congr_ae ha, integral_congr_ae hva,
    integral_finsetSum _ (fun i _ => (hp (w i) u s t).const_mul (signed (b i) s)),
    integral_finsetSum _ (fun i _ => (hi (w i) s).const_mul (signed (b i) s)),
    sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [integral_const_mul,integral_const_mul]; ring

lemma linear_grid (d z bK : ℝ) (q : Square) (N : ℕ) :
    Linear (Grid.dirichlet d z bK q N) := by
  let B := Grid.box (Grid.order q N) d (Grid.act d z bK (Grid.mesh N)) 0 .D
  change Linear (B.law.map (Grid.sample q.center (Grid.mesh N) d bK))
  by_cases hz : (∫ x, B.weight x) = 0
  · simp [RealBox.law, tilt, densityLaw, hz, Linear, cov, ccov]
  have hp : 0 ≤ B.weight := fun _ => (Real.exp_pos _).le
  have hi : Integrable B.weight := by
    by_contra h
    exact hz (integral_undef h)
  have : IsProbabilityMeasure B.law := tilt_prob hp hi (lt_of_le_of_ne
    (integral_nonneg hp) (Ne.symm hz))
  exact linear_sample _ _ _ _ _

lemma linear_limit {α : Type} {l : Filter α} [l.NeBot] {v : α → Law} {μ : Law}
    (hl : MarkLimit l v μ) (h : ∀ i, Linear (v i)) : Linear μ := by
  intro s t ι _ b w u y hu
  apply tendsto_nhds_unique (hl.single s t u y)
  exact (tendsto_finsetSum univ (fun i _ => (hl.single s t (w i) y).const_mul
    (signed (b i) s))).congr' (Eventually.of_forall fun i => (h i s t b w u y hu).symm)

theorem linear {d z bK : ℝ} {ν : Square → Law} {μ : Law}
    (hn : MarkMesh d z bK ν) (hv : MarkLimit Square.exhaust ν μ) : Linear μ :=
  linear_limit hv fun q => linear_limit (@hn q) (linear_grid d z bK q)

end Debye.Pair
