import DBRealLaw

/-! The susceptibility estimate is needed on fixed tests only. In
particular no box-independent, mesh-independent pointwise field
variance bound is smuggled into the limiting argument. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye

def Test.mass (f : Test) := ∫ x, (f.1 x)^2

def FieldBudget {α : Type} (v : α → Law) (l : Filter α) (C : ℝ) : Prop :=
  ∀ f : Test, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
    Integrable (fun a : Sample => (a.1 f)^2) (v i) ∧
    (∫ a, (a.1 f)^2 ∂v i) ≤ C * Test.mass f + ε

def MeshField (d z bK C : ℝ) : Prop :=
  ∀ f : Test, ∀ ε : ℝ, 0 < ε → ∀ᶠ q in Square.exhaust, ∀ᶠ i in atTop,
    Integrable (fun a : Sample => (a.1 f)^2) (Grid.dirichlet d z bK q i) ∧
    (∫ a, (a.1 f)^2 ∂Grid.dirichlet d z bK q i) ≤ C * Test.mass f + ε

variable {α : Type} {l : Filter α} {v : α → Law} {μ : Law} {C d z bK : ℝ}
  {ν : Square → Law}

lemma FieldBudget.mono (h : FieldBudget v l C) {l' : Filter α} (hl : l' ≤ l) :
    FieldBudget v l' C := fun f ε hε => (h f ε hε).filter_mono hl

lemma FieldBudget.coord [∀ i, IsProbabilityMeasure (v i)] (h : FieldBudget v l C) :
    CoordReal v l := by
  intro f
  refine ⟨C * f.mass + 1 + 1,?_⟩
  filter_upwards [h f 1 zero_lt_one] with i hi
  have ht : Integrable (fun a : Sample => (a.1 f)^2 + 1) (v i) :=
    hi.1.add (integrable_const 1)
  have hle (a : Sample) : ‖a.1 f‖ ≤ (a.1 f)^2+1 := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith
  have hs : Integrable (fun a : Sample => ‖a.1 f‖) (v i) :=
    ht.mono' (measurable_eval f).norm.aestronglyMeasurable
      (ae_of_all _ fun a => by rw [norm_norm]; exact hle a)
  refine ⟨hs,(integral_mono hs ht hle).trans ?_⟩
  rw [integral_add hi.1 (integrable_const _)]
  simpa using add_le_add_left hi.2 (1:ℝ)

lemma RealLimit.second [l.NeBot] [∀ i, IsProbabilityMeasure (v i)] [IsProbabilityMeasure μ]
    (h : RealLimit l v μ) (f : Test) {B : ℝ}
    (hb : ∀ᶠ i in l, Integrable (fun a : Sample => (a.1 f)^2) (v i) ∧
      (∫ a, (a.1 f)^2 ∂v i) ≤ B) :
    Integrable (fun a : Sample => (a.1 f)^2) μ ∧ (∫ a, (a.1 f)^2 ∂μ) ≤ B := by
  refine nonnegative_limit ((measurable_eval f).pow_const 2) (fun a => sq_nonneg _)
    (fun n => ?_) hb
  refine h Unit (fun _ => f) (fun x => min (x () ^ 2) n) (by fun_prop)
    ⟨n,fun x => ?_⟩
  rw [abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg _))]
  exact min_le_right _ _

theorem MeshD.field [∀ q, IsProbabilityMeasure (ν q)] (h : MeshD d z bK ν)
    (hd : 0 < d) (hb : MeshField d z bK C) : FieldBudget ν Square.exhaust C := by
  intro f ε hε
  filter_upwards [hb f ε hε] with q hq
  have := Grid.dirichlet_prob hd z bK q
  exact (h q).second f hq

theorem MeshD.basic [∀ q, IsProbabilityMeasure (ν q)] [IsProbabilityMeasure μ]
    (h : MeshD d z bK ν) (hd : 0 < d) {l : Filter Square} [l.NeBot]
    (hr : RealLimit l ν μ) : RealLinear μ ∧ EvenScreen μ := by
  refine ⟨hr.linear (Eventually.of_forall fun q =>
    (h q).linear (Eventually.of_forall (Grid.dirichlet_linear d z bK q))),?_⟩
  exact hr.even (Eventually.of_forall fun q =>
    (h q).even (Eventually.of_forall (Grid.dirichlet_even hd z bK q)))

theorem RealLimit.operator [l.NeBot] [∀ i, IsProbabilityMeasure (v i)] [IsProbabilityMeasure μ]
    (h : RealLimit l v μ) (hb : FieldBudget v l C) (hc : 0 < C) (he : EvenScreen μ) :
    Susceptible μ := by
  refine ⟨C,hc,fun f => ?_⟩
  have hr := fun ε (hε : 0 < ε) => h.second f (hb f ε hε)
  exact ⟨(memLp_two_iff_integrable_sq (measurable_eval f).aestronglyMeasurable).mpr
    (hr 1 zero_lt_one).1, he.center f,le_of_forall_pos_le_add fun ε hε => (hr ε hε).2⟩

end Debye
