import DBBLChain
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ProbabilityTheory
namespace Debye.GBL
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsGaussian μ]

variable {ι : Type} [Fintype ι]
    {a : ι → E → ℝ} {b : ι → E → StrongDual ℝ E}

structure Regular (a : ι → E → ℝ) (b : ι → E → StrongDual ℝ E) : Prop where
  bound : ∀ i, ∃ B, C1 (a i) (b i) B
  pos : ∀ i, ∃ c, 0 < c ∧ ∀ x, c ≤ a i x

def unit (μ : Measure E) (a : ι → E → ℝ) (b : ι → E → StrongDual ℝ E)
    (i:ι) (t:ℝ) (x:E) := (smooth μ (a i) t x)⁻¹ • slope μ (b i) t x
def speed (μ : Measure E) (a : ι → E → ℝ) (b : ι → E → StrongDual ℝ E)
    (i:ι) (t:ℝ) (x:E) := (smooth μ (a i) t x)⁻¹ * dt μ (b i) t x
def potential (μ : Measure E) (a : ι → E → ℝ) (c : ℝ) (t : ℝ) (x : E) :=
  Real.exp (c * ∑ i,Real.log (smooth μ (a i) t x))
def delta (μ : Measure E) (a : ι → E → ℝ) (b : ι → E → StrongDual ℝ E)
    (c t : ℝ) (x:E) := c • ∑ i, unit μ a b i t x
def effect (μ : Measure E) (a : ι → E → ℝ) (b : ι → E → StrongDual ℝ E)
    (c t : ℝ) (x:E) := potential μ a c t x * (c * ∑ i,speed μ a b i t x)

omit [SecondCountableTopology E] [CompleteSpace E] [Fintype ι] in
lemma Regular.floor (h : Regular a b) (μ : Measure E) [IsGaussian μ] (i : ι) :
    ∃ c : ℝ, 0 < c ∧ ∀ t x, c ≤ smooth μ (a i) t x := by
  obtain ⟨c,hc,he⟩ := h.pos i
  obtain ⟨M,hm⟩ := h.bound i
  refine ⟨c,hc,fun t x => ?_⟩
  simpa [smooth] using integral_mono (integrable_const c) (int_smooth μ hm t x) fun y => he _

omit [Fintype ι] in
lemma Regular.log (h : Regular a b) (μ : Measure E) [IsGaussian μ] (i : ι) :
    Nice (fun t x => Real.log (smooth μ (a i) t x))
      (fun t x => Real.cos t • unit μ a b i t x) (speed μ a b i) := by
  obtain ⟨c,hc,he⟩ := h.floor μ i
  obtain ⟨M,hm⟩ := h.bound i
  unfold speed
  simpa only [unit,smul_comm (Real.cos _)] using (nice_smooth μ hm).log hc he

lemma Regular.balance (h : Regular a b) (μ : Measure E) [IsGaussian μ] (c:ℝ) :
    Nice (fun t x => c * ∑ i,Real.log (smooth μ (a i) t x))
      (fun t x => Real.cos t • delta μ a b c t x)
      (fun t x => c * ∑ i,speed μ a b i t x) := by
  simpa only [delta,←Finset.smul_sum,smul_comm (Real.cos _)] using
    (nice_sum (h.log μ) univ).scal c

lemma Regular.main (h : Regular a b) (μ : Measure E) [IsGaussian μ] (c : ℝ) :
    Nice (potential μ a c) (fun t x => potential μ a c t x • Real.cos t • delta μ a b c t x)
      (effect μ a b c) := (h.balance μ c).exp

def reward (μ : Measure E) (a : ι → E → ℝ) (i : ι) (c t : ℝ) (x:E) :=
  potential μ a c t x * (smooth μ (a i) t x)⁻¹

def gradReward (μ : Measure E) (a : ι → E → ℝ) (b : ι → E → StrongDual ℝ E)
    (i:ι) (c t:ℝ) (x:E) :=
  reward μ a i c t x • Real.cos t • (delta μ a b c t x - unit μ a b i t x)

lemma Regular.reward (h : Regular a b) (μ : Measure E) [IsGaussian μ] (i : ι) (c t:ℝ) :
    ∃ B,C1 (GBL.reward μ a i c t) (gradReward μ a b i c t) B := by
  obtain ⟨p,hp,he⟩ := h.floor μ i
  obtain ⟨M,hm⟩ := (nice_add (h.balance μ c) ((h.log μ i).scal (-1))).exp.bounded
  have hu : ∀ x, Real.exp (-Real.log (smooth μ (a i) t x)) = (smooth μ (a i) t x)⁻¹ := by
    intro x; rw [Real.exp_neg,Real.exp_log (hp.trans_le (he t x))]
  refine ⟨M,?_⟩
  unfold gradReward GBL.reward
  have hneg (u:StrongDual ℝ E) : (-1:ℝ) • u = -u := by ext x; simp
  simpa only [potential,neg_one_mul,hneg, Real.exp_add,hu,smul_add,smul_neg,sub_eq_add_neg] using (hm t).1

lemma Regular.speed_int (h : Regular a b) (μ : Measure E) [IsGaussian μ] (i:ι) (c t:ℝ) :
    Integrable (fun x => GBL.reward μ a i c t x * dt μ (b i) t x) μ := by
  obtain ⟨B,hb⟩ := h.reward μ i c t
  obtain ⟨M,hm⟩ := h.bound i
  exact ((nice_smooth μ hm).integrable_d μ t).bdd_mul hb.cont.aestronglyMeasurable
    (Eventually.of_forall hb.bd)

def term (μ : Measure E) (a : ι → E → ℝ) (b : ι → E → StrongDual ℝ E)
    (c t:ℝ) (i:ι) (x:E) :=
  covarianceBilinDual μ (slope μ (b i) t x) (gradReward μ a b i c t x)

lemma Regular.term_int (h : Regular a b) (hz : ZeroMean μ) (i:ι) (c t:ℝ) :
    Integrable (term μ a b c t i) μ := by
  obtain ⟨M,hm⟩ := h.bound i
  obtain ⟨N,hn⟩ := h.reward μ i c t
  have cs : Continuous (slope μ (b i) t) := by
    have cb := hm.contD
    exact continuous_of_dominated (fun x => (int_slope μ hm t x).aestronglyMeasurable)
      (fun _ => Eventually.of_forall fun _ => hm.bdD _) (integrable_const M)
      (Eventually.of_forall fun y => by unfold mix; fun_prop)
  have hg := hn.contD
  have hp : 0 ≤ ∫ x, ‖x‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have mp := hm.pos
  refine (integrable_const ((∫ x, ‖x‖^2 ∂μ)*M*N)).mono'
    (show Continuous (term μ a b c t i) by unfold term; fun_prop).aestronglyMeasurable ?_
  filter_upwards with x
  have hs : ‖slope μ (b i) t x‖ ≤ M := by
    simpa [slope] using norm_integral_le_of_norm_le (μ:=μ)
      (f:=fun y => b i (mix x y t)) (integrable_const M) (Eventually.of_forall fun y => hm.bdD _)
  exact (pair_majorant hz _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hs hp) (hn.bdD _) (norm_nonneg _) (by positivity))

theorem derivative_identity (h : Regular a b) (hz : ZeroMean μ) (c t:ℝ) :
    HasDerivAt (fun t => ∫ x, potential μ a c t x ∂μ)
      (c * (-Real.sin t) * ∫ x, ∑ i, term μ a b c t i x ∂μ) t := by
  have he (x:E) : effect μ a b c t x =
      c * ∑ i,reward μ a i c t x * dt μ (b i) t x := by
    simp only [effect,speed,reward,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have had := (h.main μ c).integral_d μ t
  simp_rw [he] at had
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => h.speed_int μ i c t)] at had
  rw [integral_finsetSum _ (fun i _ => h.term_int hz i c t),mul_assoc,mul_sum]
  convert had using 2
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨M,hm⟩ := h.bound i
  obtain ⟨N,hn⟩ := h.reward μ i c t
  exact (dt_weak hz hn hm t).symm

omit [SecondCountableTopology E] [CompleteSpace E] in
lemma term_sum (μ : Measure E) (a : ι → E → ℝ) (b : ι → E → StrongDual ℝ E)
    (c t:ℝ) (x:E) :
    let Q := covarianceBilinDual μ
    let v := fun i => unit μ a b i t x
    (∑ i, term μ a b c t i x) =
      potential μ a c t x * Real.cos t * (c * Q (∑ i, v i) (∑ i,v i) - ∑ i,Q (v i) (v i)) := by
  dsimp only
  have he (i:ι) : term μ a b c t i x =
      potential μ a c t x * Real.cos t *
       (c * covarianceBilinDual μ (unit μ a b i t x) (∑ j,unit μ a b j t x) -
         covarianceBilinDual μ (unit μ a b i t x) (unit μ a b i t x)) := by
    unfold term gradReward reward delta unit
    simp only [map_smul,map_sub, _root_.smul_apply,smul_eq_mul]
    ring
  simp_rw [he]
  rw [←mul_sum,sum_sub_distrib,←mul_sum,map_sum]
  congr 3
  exact sum_congr rfl (fun _ _ => covarianceBilinDual_comm _ _)

end Debye.GBL

