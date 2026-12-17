import DBLogFrequency
import DBUvKernel

/-! Exact local stability of disjoint cutoff correlations and the
Gaussian frequency identity for fractional powers of their norms. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.Radial

variable {x y : Plane} {a b c r d p : ℝ} {q : Square} {w : Wall}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}

def edge (μ : Measure Ω) (X : Ω → Probe → ℝ) (d a b : ℝ) (z : Plane × Plane) :=
  (a^(-d)*b^(-d)) • corr μ X 1 a b z.1 z.2

lemma edge_power (hg : GaussianBox w q d μ X)
    (ha : 0 < a) (hb : 0 < b) (hx : x ∈ q.core a) (hy : y ∈ q.core b) (hp : 0 < p) :
    ((‖edge μ X d a b (x,y)‖^p : ℝ) : ℂ) =
      ((a^(-d)*b^(-d))^p) • corr μ X (Real.sqrt p) a b x y := by
  obtain ⟨v,_,h⟩ := corr_main hg ha hb hx hy
  simp only [edge,norm_smul,h 1 one_ne_zero,h _ (Real.sqrt_pos.mpr hp).ne',
    Real.sq_sqrt hp.le,one_pow,one_mul,Real.norm_eq_abs,
    Complex.norm_real,abs_of_pos (Real.exp_pos _)]
  rw [abs_of_pos (by positivity),Real.mul_rpow (by positivity) (Real.exp_pos _).le,
    ← Real.exp_mul,Complex.ofReal_mul]
  have he : -v/2*p = -(p*v)/2 := by ring
  rw [he,Complex.real_smul]

lemma edge_meas (hg : GaussianBox w q d μ X) (ha : 0 < a) (hb : 0 < b) :
    Measurable (edge μ X d a b) := by
  have := hg.1
  have hm : Measurable (fun z : Ω × (Plane × Plane) => phase (1 *
      (X z.1 (.circle z.2.1 a) - X z.1 (.circle z.2.2 b)))) := by
    apply (show Continuous phase by unfold phase; fun_prop).measurable.comp
    exact measurable_const.mul (((hg.2.2.1 _ ha).comp
      (measurable_fst.prodMk measurable_snd.fst)).sub
        ((hg.2.2.1 _ hb).comp (measurable_fst.prodMk measurable_snd.snd)))
  exact (show Measurable (fun _ : Plane × Plane => a^(-d)*b^(-d)) from measurable_const).smul (hm.stronglyMeasurable.integral_prod_left' (μ:=μ)).measurable

lemma edge_bound (hg : GaussianBox w q d μ X) (ha : 0 < a) (hb : 0 < b)
    (z : Plane × Plane) : ‖edge μ X d a b z‖ ≤ a^(-d)*b^(-d) := by
  have := hg.1
  rw [edge,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply mul_le_of_le_one_right (by positivity)
  refine (norm_integral_le_of_norm_le (integrable_const (1:ℝ))
    (ae_of_all _ (fun _ => (Grid.phase_norm _).le))).trans ?_
  simp

lemma edge_swap (hg : GaussianBox w q d μ X)
    (ha : 0 < a) (hb : 0 < b) (hx : x ∈ q.core a) (hy : y ∈ q.core b) :
    edge μ X d a b (x,y) = edge μ X d b a (y,x) := by
  obtain ⟨v,hv,h⟩ := corr_main hg ha hb hx hy
  obtain ⟨v',hv',h'⟩ := corr_main hg hb ha hy hx
  have hh : IsLUB (variational w q d (fun u => (-1) * contrast x y a b u)) v' := by
    simpa only [contrast,neg_one_mul,neg_sub] using! hv'
  have he := scaled_lub_le (-1) (by norm_num) hv hh
  simp at he
  simp only [edge,h 1 one_ne_zero,h' 1 one_ne_zero,he,mul_comm (a^(-d))]

lemma core_le {x : Plane} (hx : x ∈ q.core b) (h : a ≤ b) : x ∈ q.core a :=
  (add_le_add_right h _).trans_lt hx

lemma edge_outer (hg : GaussianBox w q d μ X) (hd : 0 < d) (ha : 0 < a) (hab : a ≤ b)
    (hr : 0 < r) (hx : x ∈ q.core b) (hy : y ∈ q.core r) (hxy : b + r ≤ sep x y) :
    edge μ X d a r (x,y) = edge μ X d b r (x,y) := by
  rcases hab.eq_or_lt with rfl|hab
  · rfl
  have hb := ha.trans hab
  obtain ⟨v,hv,h⟩ := corr_main hg ha hr (core_le hx hab.le) hy
  obtain ⟨v',hv',h'⟩ := corr_main hg hb hr hx hy
  have he := contrast_lub hd ha hab hr hx hxy hv hv'
  simp only [edge,h 1 one_ne_zero,h' 1 one_ne_zero,one_pow,one_mul,he,
    Complex.real_smul,← Complex.ofReal_mul]
  congr 1
  rw [Real.rpow_def_of_pos ha,Real.rpow_def_of_pos hb, mul_right_comm,
    mul_right_comm _ (r^(-d)) (Real.exp (-v'/2)),← Real.exp_add,← Real.exp_add]
  congr 2
  ring

lemma edge_same (μ : Measure Ω) (X : Ω → Probe → ℝ) (d a : ℝ)
    (f : Fin 2 → Plane) : edge μ X d a a (f 0,f 1) =
      circleKernel μ X d a ![true,false] f := by
  simp [edge,corr,circleKernel,Fin.sum_univ_two,Grid.charge,sub_eq_add_neg,pow_two]

end Debye.Radial
