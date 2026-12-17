import DBTiltBridge
import DBGridMix

/-! Free boundary at mesh scale: the massless Gaussian on the mean-zero plane
plus one uniform angle, tilted by the whole lattice phase.  The zero mode is
not a product of independent angles, nor is this a massive field. -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.Grid
variable {n : ℕ} {d : ℝ}

def quotientBare (p : Site n) (d : ℝ) : Measure (Heights n) :=
  ((anchor p d).law.prod angleLaw).map readFree

def freeLaw (p : Site n) (d A : ℝ) : Measure (Heights n) :=
  (quotientBare p d).tilted (box n d A 0 .N).phaseSum

def seed (q : Square) (N : ℕ) : Site (order q N) :=
  (⟨0, by unfold order; omega⟩, ⟨0, by unfold order; omega⟩)

def neumann (d z bK : ℝ) (q : Square) (N : ℕ) : Law :=
  (freeLaw (seed q N) d (act d z bK (mesh N))).map
    (sample q.center (mesh N) d bK)

lemma quotientBare_prob (p : Site n) (hd : 0 < d) :
    IsProbabilityMeasure (quotientBare p d) := by
  have := (anchor p d).prob (anchored p d hd)
  have h : Continuous (readFree (n := n)) := by
    unfold readFree centered averageH
    fun_prop
  exact (Measure.isProbabilityMeasure_map_iff h.aemeasurable).2 inferInstance

lemma freeLaw_prob (p : Site n) (hd : 0 < d) (A : ℝ) :
    IsProbabilityMeasure (freeLaw p d A) := by
  have := quotientBare_prob p hd
  let B := box n d A 0 .N
  apply isProbabilityMeasure_tilted
  refine (integrable_const (Real.exp B.budget)).mono'
    (show Continuous (fun x => Real.exp (B.phaseSum x)) by
      unfold RealBox.phaseSum; fun_prop).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact B.phaseSum_le x

@[simp] lemma freeLaw_zero (p : Site n) (hd : 0 < d) :
    freeLaw p d 0 = quotientBare p d := by
  have := quotientBare_prob p hd
  have h0 : (box n d 0 0 .N).phaseSum = 0 := by
    ext; simp [box, RealBox.phaseSum]
  rw [freeLaw, h0, tilted_zero]

lemma neumann_prob (hd : 0 < d) (z bK : ℝ) (q : Square) (N : ℕ) :
    IsProbabilityMeasure (neumann d z bK q N) :=
  (Measure.isProbabilityMeasure_map_iff (sample_measurable _ _ _ _).aemeasurable).2
    (freeLaw_prob _ hd _)

theorem neumann_has_exp (hd : 0 < d) (z bK : ℝ) (q : Square) (N : ℕ) :
    HasVertexExp (neumann d z bK q N) := by
  have := freeLaw_prob (seed q N) hd (act d z bK (mesh N))
  exact exp_at_mesh _ _ _ _ _

theorem neumann_tilt {N : ℕ} (hn : 0 < N) (hd : 0 < d) (z bK : ℝ) (q : Square) :
    (neumann d 0 bK q N).tilted (perturbVertex z (collar q).window) =
      neumann d z bK q N := by
  have ha : 0 < mesh N := by unfold mesh; positivity
  have hs (i : Site (order q N)) (y : Plane) (hy : y ∈ cell q.center (mesh N) i) :
      (collar q).window y = 1 := by
    have hi : y ∈ (collar q).inside := by
      have h := cell_subset q hn i (a:=y) (by simpa [mesh] using hy)
      change ‖y-q.center‖ < q.radius + 1
      change ‖y-q.center‖ < q.radius + 1 / (N:ℝ) at h
      exact h.trans_le (add_le_add_right (one_div_le_one_div_of_le zero_lt_one
        (show (1:ℝ) ≤ N by exact_mod_cast hn)) _ |>.trans (by simp))
    simp [Square.window, hi]
  unfold neumann
  rw [tilted_map_eq _ (sample_measurable _ _ _ _) (perturbVertex_meas _ _),
    show act d 0 bK (mesh N) = 0 by simp [act],freeLaw_zero _ hd]
  apply congrArg (fun ρ => Measure.map (sample q.center (mesh N) d bK) ρ)
  unfold freeLaw
  exact congrArg (Measure.tilted _) (funext fun x =>
    (tilt_phase q.center ha d bK z 0 .N _ hs x).symm)

theorem activate_neumann {bK : ℝ} {q : Square} {Z : ℝ} {μ : Law}
    (hd : 0 < d) (h : FiniteLaw d 0 .N q μ Z) (he : HasVertexExp μ)
    (hl : MixedLimit atTop (neumann d 0 bK q) μ)
    (hu : UniformVertexExp (neumann d 0 bK q) atTop) (z : ℝ) :
    ∃ ν Z', FiniteLaw d z .N q ν Z' ∧ HasVertexExp ν ∧
      MixedLimit atTop (neumann d z bK q) ν ∧
      UniformVertexExp (neumann d z bK q) atTop ∧
      Tendsto (fun N => ∫ a, Real.exp (perturbVertex z (collar q).window a)
        ∂neumann d 0 bK q N) atTop (𝓝 Z') := by
  have := h.normalized.2
  have : ∀ N, IsProbabilityMeasure (neumann d 0 bK q N) := neumann_prob hd 0 bK q
  have hv := neumann_has_exp hd 0 bK q
  obtain ⟨hl',he',hu'⟩ := hl.tilt z (collar q).window he hv hu
  refine ⟨_,_,h.activate he z,he',?_,?_,hl.normalizer z (collar q).window he hv hu⟩
  · intro m k c f s w
    refine (hl' c f s w).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    rw [neumann_tilt hN hd]
  · intro w t ht
    obtain ⟨C,hC⟩ := hu' w t ht
    refine ⟨C,?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ),hC] with N hN hC'
    rwa [neumann_tilt hN hd] at hC'

end Debye.Grid

