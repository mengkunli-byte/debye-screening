import DBPhaseWalk
open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
noncomputable section
namespace Debye.Recovery

/-! # Multiscale prediction at admissible finite mesh sizes
The proof includes the cross products of different steps, walks and
resolutions, including equal endpoints. No independence between observations
at different sites or different resolutions is imposed. -/
variable {V : Type*} [MeasurableSpace V] {μ : Measure V}
    {A : ℝ} {n : ℕ}

lemma sum_cov_bound (X : ℕ → V → ℝ)
    (hX : ∀ i < n, MemLp (X i) 2 μ) (ha : 0 ≤ A)
    (hc : ∀ i j, i ≤ j → j < n → dot μ (X i) (X j) ≤ A * (2:ℝ)^i / 2^j) :
    dot μ (fun x => ∑ i ∈ range n, X i x) (fun x => ∑ i ∈ range n, X i x) ≤
      3*n*A := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    let S := fun x => ∑ i ∈ range n, X i x
    have hn := hX n (Nat.lt_succ_self _)
    have hx (i) (hi : i < n) := hX i (Nat.lt_succ_of_lt hi)
    have hs : MemLp S 2 μ := memLp_finsetSum _ fun i hi => hx i (mem_range.mp hi)
    have hss : dot μ S S ≤ 3*n*A :=
      ih hx (fun i j hi hj => hc _ _ hi (Nat.lt_succ_of_lt hj))
    have hnn : dot μ (X n) (X n) ≤ A := by
      refine (hc n n le_rfl (Nat.lt_succ_self _)).trans ?_
      rw [mul_div_cancel_right₀ _ (by positivity : (2:ℝ)^n ≠ 0)]
    have hsn : dot μ S (X n) ≤ A := by
      unfold S
      rw [dot_block (fun i hi => hx i (mem_range.mp hi)) hn]
      refine (sum_le_sum (fun i hi => hc i n (mem_range.mp hi).le
        (Nat.lt_succ_self _))).trans ?_
      rw [← sum_div, ← mul_sum, div_le_iff₀ (by positivity)]
      have hg := geom_sum_mul (2:ℝ) n
      refine mul_le_mul_of_nonneg_left ?_ ha
      linarith
    have expand : dot μ (fun x => S x + X n x) (fun x => S x + X n x) =
        dot μ S S + dot μ S (X n) + (dot μ S (X n) + dot μ (X n) (X n)) := by
      simp only [dot, add_mul, mul_add]
      erw [integral_add ((hs.integrable_mul hs).add (hn.integrable_mul hs))
        ((hs.integrable_mul hn).add (hn.integrable_mul hn)),
        integral_add (hs.integrable_mul hs) (hn.integrable_mul hs),
        integral_add (hs.integrable_mul hn) (hn.integrable_mul hn)]
      simp only [Pi.mul_apply, mul_comm]
    simp only [sum_range_succ, Nat.cast_succ]
    rw [expand]
    linarith

def avg (n : ℕ) (X : ℕ → V → ℝ) (x : V) : ℝ := (∑ i ∈ range n, X i x) / n

lemma avg_risk (X : ℕ → V → ℝ) (T : V → ℝ) (hn : 0 < n)
    (hX : ∀ i < n, MemLp (X i - T) 2 μ) (ha : 0 ≤ A)
    (hc : ∀ i j, i ≤ j → j < n →
      dot μ (X i - T) (X j - T) ≤ A * (2:ℝ)^i / 2^j) :
    (∫ x, (avg n X x - T x)^2 ∂μ) ≤ 3*A/n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have eq (x : V) : (avg n X x - T x)^2 =
      (∑ i ∈ range n, (X i-T) x) * (∑ i ∈ range n, (X i-T) x) / (n:ℝ)^2 := by
    simp only [avg, Pi.sub_apply, sum_sub_distrib, sum_const, nsmul_eq_mul, card_range]
    field_simp
  simp_rw [eq]
  rw [integral_div]
  refine (div_le_div_of_nonneg_right
    (sum_cov_bound (fun i => X i - T) hX ha hc) (sq_nonneg _)).trans ?_
  apply le_of_eq
  field_simp


/-- Quantitative prediction of the difference of two translates.
Each level j has 2^j two-step legs. The observed sine coefficients are
deterministic functions of the model and phase differences. -/
theorem LogPatch.predict_displacement
    {I : Type*} [Fintype I] {J : ℕ → Type*} [∀ j, Fintype (J j)]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [BorelSpace V] [IsGaussian μ]
    {G : Type*} [NormedAddCommGroup G]
    {S : Set G} {F : G → StrongDual ℝ V} {C : G → G → ℝ}
    {α E h W B : ℝ} {p : I → ℝ} {q : (j : ℕ) → J j → ℝ}
    {x : I → G} {D : G} {w : (j : ℕ) → Walk G (J j)}
    (H : LogPatch μ F S C α E h) (hp : Weights p) (hq : ∀ j < n, Weights (q j))
    (hW : 0 ≤ W) (hB : 0 ≤ B) (hn : 0 < n) (hx : Spread p x h W)
    (hw : ∀ j < n, Admissible S x (q j) (w j) (2^j) D h B (‖D‖/(2*2^j))) :
    (∫ f, (avg n (fun j => forecast μ F p (q j) x (w j) (2^j)) f -
       target F p x D f)^2 ∂μ) ≤ 3*(pairConst α E W B * ‖D‖^2)/n := by
  have hk := pairConst_nonneg H.charge H.subcritical H.error hW hB
  refine avg_risk _ _ hn (fun j hj => forecast_mem _ _ _ (hq j hj) (hw j hj))
    (by positivity) ?_
  intro i j hij hj
  have hi := Nat.lt_of_le_of_lt hij hj
  refine ((le_abs_self _).trans (H.walk_cov hp (hq i hi) (hq j hj) hW hB hx
    (hw i hi) (hw j hj))).trans ?_
  push_cast
  apply le_of_eq
  field_simp
  ring


variable {I J G : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {F : G → StrongDual ℝ V}
  {p : I → ℝ} {q : J → ℝ} {x : I → G} {w : Walk G J}

def phases (F : G → StrongDual ℝ V) (f : V) (c : ℝ) (x : G) : ℝ × ℝ :=
  (Real.sin (F x f + c), Real.cos (F x f + c))

def observedSegment (μ : Measure V) (F : G → StrongDual ℝ V) (p : I → ℝ) (q : J → ℝ)
    (x : I → G) (a : G) (b : J → G) (φ : G → ℝ × ℝ) : ℝ :=
  ∑ j, q j * ∑ i, p i * (Real.exp (Var[⇑(F (x i + b j) - F (x i + a)); μ] / 2) *
    ((φ (x i + b j)).1 * (φ (x i + a)).2 - (φ (x i + b j)).2 * (φ (x i + a)).1))

def observed (μ : Measure V) (F : G → StrongDual ℝ V) (p : I → ℝ) (q : J → ℝ)
    (x : I → G) (w : Walk G J) (n : ℕ) (φ : G → ℝ × ℝ) :=
  ∑ t ∈ range n, (observedSegment μ F p q x (w.node t) (w.bend t) φ -
      observedSegment μ F p q x (w.node (t+1)) (w.bend t) φ)

lemma observed_continuous :
    Continuous (observed μ F p q x w n) := by
  unfold observed observedSegment
  fun_prop

lemma observed_eq (c : ℝ) (f : V) :
    observed μ F p q x w n (phases F f c) = forecast μ F p q x w n f := by
  simp only [observed, observedSegment, phases, ← Real.sin_sub,
    add_sub_add_right_eq_sub, forecast, segment, mix, estimate, sub_apply]

lemma observed_local {S : Set G} {D : G} {h B r : ℝ}
    (hw : Admissible S x q w n D h B r)
    {φ ψ : G → ℝ × ℝ} (hφ : Set.EqOn φ ψ S) :
    observed μ F p q x w n φ = observed μ F p q x w n ψ := by
  unfold observed
  refine sum_congr rfl (fun t ht => ?_)
  have ht₀ := mem_range.mp ht
  have a (i) := hφ (hw.nodes t ht₀.le i)
  have b (i) := hφ (hw.nodes (t+1) ht₀ i)
  have d (i j) := hφ (hw.bends t ht₀ i j)
  simp only [observedSegment, a, b, d]

/-- In particular a *single continuous local function of the phases*
works even with an arbitrary (possibly data-dependent) common phase. -/
theorem LogPatch.continuous_predictor
    {J' : ℕ → Type*} [∀ j, Fintype (J' j)]
    [BorelSpace V] [IsGaussian μ]
    {S : Set G} {C : G → G → ℝ}
    {α E h W B : ℝ} {q' : (j : ℕ) → J' j → ℝ}
    {D : G} {v : (j : ℕ) → Walk G (J' j)}
    (H : LogPatch μ F S C α E h) (hp : Weights p) (hq : ∀ j < n, Weights (q' j))
    (hW : 0 ≤ W) (hB : 0 ≤ B) (hn : 0 < n) (hx : Spread p x h W)
    (hw : ∀ j < n, Admissible S x (q' j) (v j) (2^j) D h B (‖D‖/(2*2^j))) :
    ∃ P : (G → ℝ × ℝ) → ℝ, Continuous P ∧
      (∀ φ ψ, Set.EqOn φ ψ S → P φ = P ψ) ∧
      ∀ c : V → ℝ, (∫ f, (P (phases F f (c f)) - target F p x D f)^2 ∂μ)
       ≤ 3*(pairConst α E W B * ‖D‖^2)/n := by
  let P := avg n (fun j => observed μ F p (q' j) x (v j) (2^j))
  refine ⟨P, ?_, ?_, ?_⟩
  · unfold P avg
    refine Continuous.div_const (continuous_finsetSum _ fun i _ => observed_continuous) _
  · intro φ ψ hφ
    unfold P avg
    rw [sum_congr (s₂:=range n) rfl (fun i hi =>
      observed_local (μ:=μ) (F:=F) (hw i (mem_range.mp hi)) hφ)]
  · intro c
    simp only [P, avg, observed_eq]
    exact H.predict_displacement hp hq hW hB hn hx hw

end Debye.Recovery
