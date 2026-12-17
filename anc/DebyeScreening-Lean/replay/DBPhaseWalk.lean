import DBPhaseMixed
open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
noncomputable section
namespace Debye.Recovery

/-! # Actual two-step observations, deterministic telescoping, and error covariance -/
variable {I J J' : Type*} [Fintype I] [Fintype J] [Fintype J']
  {V : Type*} [MeasurableSpace V] {μ : Measure V}
  {G : Type*} [NormedAddCommGroup G]
  {α E W B r h : ℝ} {p : I → ℝ} {q : J → ℝ} {q' : J' → ℝ}
  {n m : ℕ}

lemma dot_sub_left {X Y Z : V → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hZ : MemLp Z 2 μ) :
    dot μ (X-Y) Z = dot μ X Z - dot μ Y Z := by
  simp only [dot, Pi.sub_apply, sub_mul]
  erw [integral_sub (hX.integrable_mul hZ) (hY.integrable_mul hZ)]
  rfl

lemma dot_sub_right {X Y Z : V → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hZ : MemLp Z 2 μ) :
    dot μ Z (X-Y) = dot μ Z X - dot μ Z Y := by
  rw [dot_comm, dot_sub_left hX hY hZ, dot_comm μ X Z, dot_comm μ Y Z]

lemma dot_four {X Y U V' : V → ℝ} {D : ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hU : MemLp U 2 μ) (hV : MemLp V' 2 μ)
    (h₁ : |dot μ X U| ≤ D) (h₂ : |dot μ X V'| ≤ D)
    (h₃ : |dot μ Y U| ≤ D) (h₄ : |dot μ Y V'| ≤ D) :
    |dot μ (X-Y) (U-V')| ≤ 4*D := by
  rw [dot_sub_left hX hY (hU.sub hV), dot_sub_right hU hV hX, dot_sub_right hU hV hY]
  refine (abs_sub _ _).trans ?_
  linarith [abs_sub (dot μ X U) (dot μ X V'), abs_sub (dot μ Y U) (dot μ Y V')]

omit [Fintype I] in
lemma dot_block {s : Finset I} {F : I → V → ℝ} {H : V → ℝ}
    (hF : ∀ i ∈ s, MemLp (F i) 2 μ) (hH : MemLp H 2 μ) :
    dot μ (fun x => ∑ i ∈ s, F i x) H = ∑ i ∈ s, dot μ (F i) H := by
  simp only [dot, sum_mul]
  exact integral_finsetSum _ fun i hi => (hF i hi).integrable_mul hH

structure Walk (G J : Type*) where
  node : ℕ → G
  bend : ℕ → J → G

/-- A route of n two-step legs. There is no isotropy hypothesis on the jitter. -/
structure Admissible (S : Set G) (x : I → G) (q : J → ℝ) (w : Walk G J)
    (n : ℕ) (D : G) (h B r : ℝ) : Prop where
  start : w.node 0 = 0
  stop : w.node n = D
  nodes : ∀ t ≤ n, ∀ i, x i + w.node t ∈ S
  bends : ∀ t < n, ∀ i j, x i + w.bend t j ∈ S
  length₀ : ∀ t < n, ∀ j, ‖w.bend t j - w.node t‖ ≤ 2*r
  length₁ : ∀ t < n, ∀ j, ‖w.bend t j - w.node (t+1)‖ ≤ 2*r
  spread : ∀ t < n, Spread q (w.bend t) h (B/r^2)
  radius : h ≤ r

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

def segment (μ : Measure V) (F : G → StrongDual ℝ V) (p : I → ℝ) (q : J → ℝ)
    (x : I → G) (a : G) (b : J → G) :=
  mix q fun j => mix p fun i => estimate μ (F (x i + b j) - F (x i + a))

def target (F : G → StrongDual ℝ V) (p : I → ℝ) (x : I → G) (D : G) :=
  mix p fun i => fun f => F (x i + D) f - F (x i) f

def forecast (μ : Measure V) (F : G → StrongDual ℝ V) (p : I → ℝ) (q : J → ℝ)
    (x : I → G) (w : Walk G J) (n : ℕ) (f : V) :=
  ∑ t ∈ range n, (segment μ F p q x (w.node t) (w.bend t) f -
      segment μ F p q x (w.node (t+1)) (w.bend t) f)

def leg (μ : Measure V) (F : G → StrongDual ℝ V) (p : I → ℝ) (q : J → ℝ)
    (x : I → G) (w : Walk G J) (t : ℕ) :=
  spreadError μ F p q x (w.node t) (w.bend t) -
  spreadError μ F p q x (w.node (t+1)) (w.bend t)

lemma leg_eq (μ : Measure V) (F : G → StrongDual ℝ V) (p : I → ℝ)
    (hq : Weights q) (x : I → G) (w : Walk G J) (t : ℕ) (f : V) :
    leg μ F p q x w t f =
      (segment μ F p q x (w.node t) (w.bend t) f -
       segment μ F p q x (w.node (t+1)) (w.bend t) f) -
      (target F p x (w.node (t+1)) f - target F p x (w.node t) f) := by
  simp only [leg, Pi.sub_apply, spreadError, edgeError, mix, segment, target, residual,
    sub_apply, mul_sub, sum_sub_distrib]
  simp only [← sum_mul, hq.norm, one_mul]
  ring

lemma forecast_error {S : Set G} {x : I → G} {w : Walk G J} {D : G}
    (μ : Measure V) (F : G → StrongDual ℝ V) (p : I → ℝ) (hq : Weights q)
    (hw : Admissible S x q w n D h B r) :
    forecast μ F p q x w n - target F p x D =
      (fun f => ∑ t ∈ range n, leg μ F p q x w t f) := by
  funext f
  simp only [leg_eq μ F p hq, Pi.sub_apply]
  rw [sum_sub_distrib, sum_range_sub (fun i => target F p x (w.node i) f),
    hw.start, hw.stop]
  simp [target, mix, forecast]

variable [BorelSpace V] [IsGaussian μ]
  {S : Set G} {x : I → G} {w : Walk G J} {w' : Walk G J'} {D : G}
  {F : G → StrongDual ℝ V} {C : G → G → ℝ} {s : ℝ}

lemma leg_mem (μ : Measure V) [IsGaussian μ] (F : G → StrongDual ℝ V)
    (p : I → ℝ) (q : J → ℝ) (x : I → G) (w : Walk G J) (t : ℕ) :
    MemLp (leg μ F p q x w t) 2 μ :=
  (spreadError_mem μ F p q x (w.node t) (w.bend t)).sub
    (spreadError_mem μ F p q x (w.node (t+1)) (w.bend t))

lemma forecast_mem (μ : Measure V) [IsGaussian μ] (F : G → StrongDual ℝ V)
    (p : I → ℝ) (hq : Weights q) (hw : Admissible S x q w n D h B r) :
    MemLp (forecast μ F p q x w n - target F p x D) 2 μ := by
  rw [forecast_error μ F p hq hw]
  exact memLp_finsetSum _ fun t _ => leg_mem _ _ _ _ _ _ _

lemma LogPatch.leg_cov
    (H : LogPatch μ F S C α E h) (hp : Weights p) (hq : Weights q) (hq' : Weights q')
    (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hx : Spread p x h W)
    (hw : Admissible S x q w n D h B r) (hw' : Admissible S x q' w' m D h B s)
    {i j : ℕ} (hi : i < n) (hj : j < m) :
    |dot μ (leg μ F p q x w i) (leg μ F p q' x w' j)| ≤
    4 * (pairConst α E W B * s^2) := by
  have est {a a' : G} := H.oriented_pair (a:=a) (a':=a') (b:=w.bend i) hp hq hq' hW hB hw'.radius hx (hw'.spread j hj)
  have hi₁ := hw.nodes i hi.le
  have hi₂ := hw.nodes (i+1) hi
  have hj₁ := hw'.nodes j hj.le
  have hj₂ := hw'.nodes (j+1) hj
  exact dot_four (spreadError_mem μ F p q x _ _) (spreadError_mem μ F p q x _ _)
    (spreadError_mem μ F p q' x _ _) (spreadError_mem μ F p q' x _ _)
    (est hi₁ (hw.bends i hi) hj₁ (hw'.bends j hj) (hw'.length₀ j hj))
    (est hi₁ (hw.bends i hi) hj₂ (hw'.bends j hj) (hw'.length₁ j hj))
    (est hi₂ (hw.bends i hi) hj₁ (hw'.bends j hj) (hw'.length₀ j hj))
    (est hi₂ (hw.bends i hi) hj₂ (hw'.bends j hj) (hw'.length₁ j hj))

theorem LogPatch.walk_cov
    (H : LogPatch μ F S C α E h) (hp : Weights p) (hq : Weights q) (hq' : Weights q')
    (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hx : Spread p x h W)
    (hw : Admissible S x q w n D h B r) (hw' : Admissible S x q' w' m D h B s) :
    |dot μ (forecast μ F p q x w n - target F p x D)
      (forecast μ F p q' x w' m - target F p x D)| ≤
    n * (m * (4 * (pairConst α E W B * s^2))) := by
  rw [forecast_error μ F p hq hw, forecast_error μ F p hq' hw']
  have h₁ (i : ℕ) := leg_mem μ F p q x w i
  have h₂ (j : ℕ) := leg_mem μ F p q' x w' j
  rw [dot_block (fun i _ => h₁ i) (memLp_finsetSum _ (fun j _ => h₂ j))]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (m * (4 * (pairConst α E W B * s^2))) (fun i hi => ?_)).trans ?_
  · rw [dot_comm, dot_block (fun j _ => h₂ j) (h₁ i)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (4 * (pairConst α E W B * s^2)) (fun j hj => ?_)).trans ?_
    · rw [dot_comm]
      exact H.leg_cov hp hq hq' hW hB hx hw hw' (mem_range.mp hi) (mem_range.mp hj)
    · rw [card_range, nsmul_eq_mul]
  · rw [card_range, nsmul_eq_mul]

end Debye.Recovery
