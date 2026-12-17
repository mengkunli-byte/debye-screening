import DBHomogeneity
import DBWideBound
import DBScaledFrame

/-! Passing from the unit activity to arbitrary activity. On the compact
range of distances that shrinks below ten units, we use only the absolute
bound obtained by putting probability of connection at most one. -/
open MeasureTheory Filter
noncomputable section
namespace Debye
variable {d z bK c C : ℝ} {μ : Law} {ν : Family} {Z : Partitions}

theorem Grid.path_zero (hd : 0 < d) (z bK : ℝ) : Grid.ConnectionDecay d z bK 0 := by
  intro R _
  refine ⟨1,zero_lt_one,?_⟩
  intro q r D _ _ _ _ δ hδ
  filter_upwards with Q
  filter_upwards with j
  intro a b _ _
  let B := stage d z bK Q j
  have hb : B.Grounded := grounded _ d _ _ .D hd le_rfl (Or.inl rfl)
  have := B.prob hb
  have ha := expectation_abs B.law (f:=B.cprob a b) (M:=1) fun x => by
    rw [abs_of_nonneg (B.cprob_nonneg a b hb x)]
    exact B.cprob_le a b hb x
  refine ((le_abs_self _).trans ha).trans ?_
  simp [hδ.le]

theorem finiteFamily.local_bounds (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1)
    (hz : 0 < z) (hC : 0 < C) (hχ : Grid.NeutralChi d z (Grid.renorm d) C)
    (hv : VertexMoments (ν .D) μ) : VertexDecay μ 0 ∧ SingleBound μ 0 := by
  have hg := hχ.to_whole.to_dir hd hz.le
  have hh := Grid.path_zero hd z (Grid.renorm d)
  have hx := hf.markMesh hd hd1
  exact ⟨((Grid.score_marks hd hd1 z _).mesh hd hz.le (by positivity) hg hh).limit hx hv.marks,
    ((Grid.score_fixed hd hd1 z _).mesh hd hz.le (by positivity) hg hh).limit hx hv.marks⟩

namespace Dilation
variable (r : ℝ) (hr : 0 < r) (d : ℝ)

private lemma absorb {c r D K : ℝ} (hc : 0 < c) (hK : 0 < K) (h : r*D ≤ 10) :
    K * Real.exp (-0*D) ≤ K * Real.exp (10*c) * Real.exp (-(c*r)*D) := by
  rw [mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hK.le

theorem products (hm : HomogeneousMarks μ) (hp : WideProducts μ c)
    (hc : 0 < c) (hz : VertexDecay (μ.map (map r hr d)) 0) :
    VertexDecay (μ.map (map r hr d)) (c*r) := by
  intro k
  obtain ⟨A,hA,ha⟩ := hz k
  obtain ⟨B,hB,hb⟩ := hp (r*(1/2)) (by positivity) k
  let H := 1+r^(d-2)
  have ht : 0 < r^(d-2) := Real.rpow_pos_of_pos hr _
  have hH : 1 ≤ H := le_add_of_nonneg_right ht.le
  refine ⟨max (A*Real.exp (10*c)) (H^k*B),lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  intro q q' D hD i j hij s t w u hw hu
  rcases le_total (r*D) 10 with h|h
  · exact (ha q q' D hD i j hij s t w u hw hu).trans
      ((absorb hc hA h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  rw [mark_cov r hr d s t w u hm]
  have hh := hb (box r hr q) (box r hr q') (r*D)
    (congrArg (r*·) hD.1) (congrArg (r*·) hD.2.1) (separated r hr hD.2.2.2) h
    i j hij s t (unscaled r hr ∘ w) (unscaled r hr ∘ u)
    (fun l => ⟨unscaled_local r hr (hw l).1, fun _ => (hw l).2 _⟩)
    (fun l => ⟨unscaled_local r hr (hu l).1, fun _ => (hu l).2 _⟩)
  have hh' : (r^(d-2))^(i+j) ≤ H^k :=
    (pow_le_pow_left₀ ht.le (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ hH hij)
  refine (mul_le_mul hh' hh (norm_nonneg _) (pow_nonneg (zero_le_one.trans hH) _)).trans ?_
  rw [←mul_assoc,show -c*(r*D) = -(c*r)*D by ring]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

lemma weight_size (w : Weight) :
    (∫ x, ‖weight r hr d w x‖) = (r^(d-2)*r^2) * ∫ x, ‖w x‖ := by
  simp only [weight,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hr (d-2)),
    integral_const_mul]
  rw [integral_scale r hr (fun x => ‖w x‖),smul_eq_mul,mul_assoc]

theorem singles (hp : WideSingles μ c) (hc : 0 < c)
    (hz : SingleBound (μ.map (map r hr d)) 0) :
    SingleBound (μ.map (map r hr d)) (c*r) := by
  obtain ⟨A,hA,ha⟩ := hz
  obtain ⟨B,hB,hb⟩ := hp (r*(1/2)) (by positivity)
  refine ⟨max (A*Real.exp (10*c)) (B*(r^(d-2)*r^2)^2),
    lt_of_lt_of_le (by positivity) (le_max_left _ _),?_⟩
  intro s t q q' D hD w u hw hu
  have ha' : 0 ≤ ∫ x, ‖w x‖ := integral_nonneg fun _ => norm_nonneg _
  have hb' : 0 ≤ ∫ x, ‖u x‖ := integral_nonneg fun _ => norm_nonneg _
  rcases le_total (r*D) 10 with h|h
  · exact (ha s t q q' D hD w u hw hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((absorb hc hA h).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) ha') hb')
  have hh := hb (box r hr q) (box r hr q') (r*D)
    (congrArg (r*·) hD.1) (congrArg (r*·) hD.2.1) (separated r hr hD.2.2.2) h
    s t (weight r hr d w) (weight r hr d u)
    (fun x hx => by simp only [weight,hw _ (mt (closed' r hr q x).mpr hx),smul_zero])
    (fun x hx => by simp only [weight,hu _ (mt (closed' r hr q' x).mpr hx),smul_zero])
  rw [weight_size r hr d,weight_size r hr d] at hh
  have hf := (measurable_map r hr d).aemeasurable (μ:=μ)
  have h₁ := measurable_vertex w s
  have h₂ := measurable_vertex u t
  unfold ccov
  rw [integral_map hf (show Measurable (fun a => Vertex w s a * Vertex u t a)
    from h₁.mul h₂).aestronglyMeasurable,integral_map hf h₁.aestronglyMeasurable,
    integral_map hf h₂.aestronglyMeasurable]
  refine hh.trans ?_
  rw [show -c*(r*D) = -(c*r)*D by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) ha') hb')
  exact le_of_eq (by ring)
end Dilation
end Debye
