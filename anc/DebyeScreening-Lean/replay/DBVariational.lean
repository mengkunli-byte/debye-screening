import DBIsoMeas
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # Riesz construction from a possibly degenerate energy form

The ray of admissible trials is not endowed with a normed-space instance.
Instead, it is embedded by its actual energy gradients, with null vectors
allowed. A uniform finite upper bound on the variational score suffices
to prove existence of its representer. -/
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace Classical
noncomputable section
namespace Debye.Variation

variable {H T : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {V : T → H} {a : T → ℝ}

def LinearData (V : T → H) (a : T → ℝ) : Prop :=
  ∀ (u v : T) (r s : ℝ), ∃ w, V w = r • V u + s • V v ∧ a w = r * a u + s * a v

def score (V : T → H) (a : T → ℝ) (u : T) := 2 * a u - ‖V u‖^2

def Represents (V : T → H) (a : T → ℝ) (v : H) : Prop :=
  v ∈ closure (Set.range V) ∧ ∀ u, ⟪v,V u⟫ = a u

omit [InnerProductSpace ℝ H] in
lemma bounded {C : ℝ} (hc : 0 ≤ C) (h : ∀ u, (a u)^2 ≤ C * ‖V u‖^2) :
    BddAbove (Set.range (score V a)) := by
  refine ⟨C,?_⟩
  rintro _ ⟨u,rfl⟩
  unfold score
  nlinarith [h u,sq_nonneg (C-‖V u‖^2),sq_nonneg ‖V u‖]

lemma midpoint (hl : LinearData V a) {M : ℝ} (hm : ∀ u, score V a u ≤ M) (u v : T) :
    dist (V u) (V v)^2 ≤ 2*(M-score V a u)+2*(M-score V a v) := by
  obtain ⟨w,hv,ha⟩ := hl u v (1/2) (1/2)
  have hb := hm w
  unfold score at *
  rw [hv,← smul_add,ha,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),
    mul_pow,norm_add_sq_real] at hb
  rw [dist_eq_norm,norm_sub_sq_real]
  linarith

theorem represent [Nonempty T] [CompleteSpace H]
    (hl : LinearData V a) (hb : BddAbove (Set.range (score V a))) :
    ∃ v, Represents V a v := by
  let M := sSup (Set.range (score V a))
  have hm (u : T) : score V a u ≤ M := le_csSup hb ⟨u,rfl⟩
  obtain ⟨b,_,ht,hb'⟩ := exists_seq_tendsto_sSup (Set.range_nonempty _) hb
  choose t he using hb'
  have hseq : CauchySeq (V ∘ t) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := (ht.eventually (lt_mem_nhds
      (show M-ε^2/4 < M by nlinarith))).exists_forall_of_atTop
    refine ⟨N,fun i hi j hj => ?_⟩
    have hm' := midpoint hl hm (t i) (t j)
    rw [he,he] at hm'
    change dist (V (t i)) (V (t j)) < ε
    nlinarith [hN i hi,hN j hj]
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hseq
  refine ⟨x,mem_closure_of_tendsto hx (Eventually.of_forall fun n => ⟨t n,rfl⟩),fun u => ?_⟩
  have heuler (r : ℝ) : 2*r*(a u - ⟪x,V u⟫) ≤ r^2 * ‖V u‖^2 := by
    have hc : Tendsto (fun n => b n + 2*r*(a u - ⟪V (t n),V u⟫) - r^2 * ‖V u‖^2)
        atTop (𝓝 (M + 2*r*(a u - ⟪x,V u⟫) - r^2 * ‖V u‖^2)) :=
      (ht.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub
        (hx.inner tendsto_const_nhds)))).sub tendsto_const_nhds
    have hi : M + 2*r*(a u - ⟪x,V u⟫) - r^2 * ‖V u‖^2 ≤ M := by
      refine le_of_tendsto' hc ?_
      intro n
      obtain ⟨w,hv,ha⟩ := hl (t n) u 1 r
      have hz := hm w
      rw [score,hv,ha,one_smul,norm_add_sq_real,real_inner_smul_right,norm_smul,
        Real.norm_eq_abs,mul_pow,sq_abs] at hz
      rw [← he n,score]
      linarith
    linarith
  let R := ‖V u‖^2
  let z := a u - ⟪x,V u⟫
  have hr : 0 ≤ R := sq_nonneg _
  have hs : 2*(z/(R+1))*z ≤ (z/(R+1))^2 * R := heuler _
  field_simp at hs
  have hh : z = 0 := by nlinarith [mul_nonneg (sq_nonneg z) hr]
  exact (sub_eq_zero.mp hh).symm

lemma Represents.lub {v : H} (hv : Represents V a v) :
    IsLUB (Set.range (score V a)) (‖v‖^2) := by
  constructor
  · rintro _ ⟨i,rfl⟩
    rw [score, ← hv.2]
    have hh := sq_nonneg ‖v - V i‖
    rw [norm_sub_sq_real] at hh
    linarith
  · intro b hb
    by_contra! h
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := Metric.mem_closure_iff.mp hv.1 _
      (Real.sqrt_pos.mpr (sub_pos.mpr h))
    have hs := (Real.lt_sqrt dist_nonneg).mp hi
    rw [dist_eq_norm,norm_sub_sq_real,hv.2] at hs
    have ht : score V a i ≤ b := hb ⟨i,rfl⟩
    unfold score at ht
    linarith

end Debye.Variation

namespace Debye.Variation
variable {H T : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [Nonempty T] {V : T → H}

omit [InnerProductSpace ℝ H] in
lemma countable_trials [SecondCountableTopology H] (V : T → H) :
    ∃ t : ℕ → T, closure (Set.range V) ⊆ closure (Set.range (V ∘ t)) := by
  have : Nonempty (Set.range V) := ⟨⟨_,⟨Classical.arbitrary T,rfl⟩⟩⟩
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq (Set.range V)
  choose t he using fun n => (d n).property
  refine ⟨t,closure_minimal ?_ isClosed_closure⟩
  intro v hv
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := hd.exists_dist_lt ⟨v,hv⟩ hε
  exact ⟨_,⟨n,rfl⟩,by rw [Function.comp_apply,he]; exact hn⟩

theorem measurable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {X : Type} [MeasurableSpace X] {a : X → T → ℝ} {F : X → H}
    (h : ∀ x, Represents V (a x) (F x)) (ha : ∀ t, Measurable (fun x => a x t)) :
    Measurable F := by
  obtain ⟨t,ht⟩ := countable_trials V
  have ht' (x : X) : Represents (V ∘ t) (a x ∘ t) (F x) :=
    ⟨ht (h x).1,fun n => (h x).2 _⟩
  have hn : Measurable (fun x => ‖F x‖^2) := by
    have he (x : X) : ‖F x‖^2 = ⨆ n, score (V ∘ t) (a x ∘ t) n :=
      (ht' x).lub.csSup_eq (Set.range_nonempty _ ) |>.symm
    simp_rw [he]
    exact Measurable.iSup fun i =>
      ((ha (t i)).const_mul 2).sub_const (‖V (t i)‖^2)
  have hd (n : ℕ) : Measurable fun x => dist (F x) (V (t n)) := by
    have hs : Measurable fun x => dist (F x) (V (t n)) ^ 2 := by
      simp only [dist_eq_norm,norm_sub_sq_real,(h _).2]
      exact (hn.sub ((ha _).const_mul _)).add_const _
    simpa only [Function.comp_def, Real.sqrt_sq dist_nonneg] using Real.continuous_sqrt.measurable.comp hs
  let r (n : ℕ) := (1/2:ℝ)^n
  have hu (n : ℕ) (x : X) : ∃ i, dist (F x) (V (t i)) < r n := by
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := Metric.mem_closure_iff.mp (ht' x).1 (r n)
      (by unfold r; positivity)
    exact ⟨i,hi⟩
  let k (n : ℕ) (x : X) := Nat.find (hu n x)
  have hk (n : ℕ) : Measurable (k n) := measurable_find (hu n)
    (fun i => measurableSet_lt (hd i) measurable_const)
  refine measurable_of_tendsto_metrizable
    (f:=fun n x => V (t (k n x))) (fun n => (measurable_of_countable (V ∘ t)).comp (hk n)) ?_
  rw [tendsto_pi_nhds]
  intro x
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [dist_comm]; exact (Nat.find_spec (hu n x)).le)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

theorem Represents.combination {I : Type} [Fintype I] {a : I → T → ℝ}
    {u : I → H} (h : ∀ i, Represents V (a i) (u i)) (c : I → ℝ)
    (hv : ∀ s t : T, ∀ r b : ℝ, ∃ w, V w = r • V s + b • V t) :
    Represents V (fun t => ∑ i, c i * a i t) (∑ i, c i • u i) := by
  let W : Submodule ℝ H :=
    { carrier := Set.range V
      add_mem' := by
        rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩
        simpa only [Set.mem_range,one_smul] using hv s t 1 1
      zero_mem' := by
        let s : T := Classical.arbitrary T
        simpa only [Set.mem_range,zero_smul,add_zero] using hv s s 0 0
      smul_mem' := by
        rintro b _ ⟨s,rfl⟩
        simpa only [Set.mem_range,zero_smul,add_zero] using hv s s b 0 }
  refine ⟨W.topologicalClosure.sum_mem (fun i _ =>
    W.topologicalClosure.smul_mem _ (h i).1),fun t => ?_⟩
  rw [sum_inner]
  simp only [real_inner_smul_left,(h _).2]

end Debye.Variation
