import DBPhasePairs
open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
noncomputable section
namespace Debye.Recovery

/-! # Finite averages of genuine increments
All walks below use observations of one and the same surface, not
independent redraws at different steps or at different resolutions. -/
variable {I J : Type*} [Fintype I] [Fintype J]
  {V : Type*} [MeasurableSpace V] {μ : Measure V}
  {G : Type*} [NormedAddCommGroup G]
  {α E W B r h : ℝ} {p : I → ℝ} {q : J → ℝ}

structure Weights (p : I → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  norm : ∑ i, p i = 1

def mix (p : I → ℝ) (F : I → V → ℝ) (x : V) : ℝ := ∑ i, p i * F i x

def dot (μ : Measure V) (F H : V → ℝ) : ℝ := ∫ x, F x * H x ∂μ

lemma dot_comm (μ : Measure V) (F H : V → ℝ) : dot μ F H = dot μ H F := by
  simp only [dot, mul_comm]

lemma mix_mem {F : I → V → ℝ} (p : I → ℝ) (hF : ∀ i, MemLp (F i) 2 μ) :
    MemLp (mix p F) 2 μ := by
  exact memLp_finsetSum _ fun i _ => (hF i).const_smul (p i)

lemma dot_mix_left {F : I → V → ℝ} {H : V → ℝ} (p : I → ℝ)
    (hF : ∀ i, MemLp (F i) 2 μ) (hH : MemLp H 2 μ) :
    dot μ (mix p F) H = ∑ i, p i * dot μ (F i) H := by
  have hi (i : I) : Integrable (fun x => p i * (F i x * H x)) μ :=
    ((hF i).integrable_mul hH).const_mul (p i)
  simp only [dot, mix, sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_const_mul]

lemma dot_mix_right {H : J → V → ℝ} {F : V → ℝ} (q : J → ℝ)
    (hF : MemLp F 2 μ) (hH : ∀ j, MemLp (H j) 2 μ) :
    dot μ F (mix q H) = ∑ j, q j * dot μ F (H j) := by
  rw [dot_comm, dot_mix_left q hH hF]
  exact sum_congr rfl fun i _ => by rw [dot_comm]

lemma dot_mix_mix {F : I → V → ℝ} {H : J → V → ℝ} (p : I → ℝ) (q : J → ℝ)
    (hF : ∀ i, MemLp (F i) 2 μ) (hH : ∀ j, MemLp (H j) 2 μ) :
    dot μ (mix p F) (mix q H) = ∑ i, p i * ∑ j, q j * dot μ (F i) (H j) := by
  rw [dot_mix_left p hF (mix_mem q hH)]
  exact sum_congr rfl fun i _ => by rw [dot_mix_right q (hF i) hH]

lemma mix_abs {K : I → ℝ} {M : ℝ} (hp : Weights p) (b : ∀ i, |K i| ≤ M) :
    |∑ i, p i * K i| ≤ M := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ i, p i * M) (sum_le_sum fun i _ => ?_) ?_
  · rw [abs_mul, abs_of_nonneg (hp.nonneg i)]
    exact mul_le_mul_of_nonneg_left (b i) (hp.nonneg i)
  · rw [← sum_mul, hp.norm, one_mul]

def distH (h : ℝ) (x y : G) : ℝ := max ‖x-y‖ h

def Spread (p : I → ℝ) (x : I → G) (h W : ℝ) : Prop :=
  ∀ b : G, SmallBall univ p (fun i => distH h (x i) b) W

lemma Spread.shift {x : I → G} (hx : Spread p x h W) (a : G) :
    Spread p (fun i => x i + a) h W := by
  intro b
  have he (i : I) : distH h (x i+a) b = distH h (x i) (b-a) := by
    unfold distH; rw [sub_sub_eq_add_sub]
  simp_rw [he]
  exact hx _

lemma distH_symm (h : ℝ) (x y : G) : distH h x y = distH h y x := by
  rw [distH, distH, norm_sub_rev]

lemma distH_lip (h : ℝ) (x y z : G) :
    |distH h x y - distH h x z| ≤ ‖z-y‖ := by
  unfold distH
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_norm_sub_norm_le _ _).trans ?_)
  rw [sub_sub_sub_cancel_left]

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [BorelSpace V]

/-- A local, nonperiodic covariance specification on contrast space.
It imposes no condition on the common choice of additive constant. -/
structure LogPatch (μ : Measure V) (F : G → StrongDual ℝ V) (S : Set G)
    (C : G → G → ℝ) (α E h : ℝ) : Prop where
  positive : 0 < h
  charge : 0 ≤ α
  subcritical : α < 2
  error : 0 ≤ E
  potential : ∀ a ∈ S, ∀ b ∈ S, Potential α E h (distH h a b) (C a b)
  centre : ∀ a ∈ S, ∀ b ∈ S, (∫ f, (F b - F a) f ∂μ) = 0
  kernel : ∀ a ∈ S, ∀ b ∈ S, ∀ x ∈ S, ∀ y ∈ S,
    cov[⇑(F b - F a), ⇑(F y - F x); μ] = C a x - C a y - (C b x - C b y)

variable [IsGaussian μ] {F : G → StrongDual ℝ V} {S : Set G} {C : G → G → ℝ}

def edgeError (μ : Measure V) (F : G → StrongDual ℝ V) (p : I → ℝ) (a b : I → G) :=
  mix p (fun i => residual μ (F (b i) - F (a i)))

omit [NormedAddCommGroup G] in
lemma edgeError_mem (μ : Measure V) [IsGaussian μ] (F : G → StrongDual ℝ V)
    (p : I → ℝ) (a b : I → G) : MemLp (edgeError μ F p a b) 2 μ :=
  mix_mem _ (fun i => residual_memLp μ (F (b i)-F (a i)))

lemma LogPatch.edge_short
    (H : LogPatch μ F S C α E h)
    (hp : Weights p) (hq : Weights q)
    (hW : 0 ≤ W) (hB : 0 ≤ B) (hr : h ≤ r)
    {a b : I → G} {x : G} {y : J → G}
    (ha : Spread p a h W) (hb : Spread p b h W) (hy : Spread q y h (B/r^2))
    (ma : ∀ i, a i ∈ S) (mb : ∀ i, b i ∈ S)
    (mx : x ∈ S) (my : ∀ j, y j ∈ S)
    (hl : ∀ j, ‖y j - x‖ ≤ 2*r) :
    |dot μ (edgeError μ F p a b) (edgeError μ F q (fun _ => x) y)| ≤
      pairConst α E W B * r^2 := by
  unfold edgeError
  rw [dot_mix_mix p q (fun i => residual_memLp μ _) (fun j => residual_memLp μ _)]
  refine residual_bilinear (μ:=μ) (fun i => F (b i)-F (a i))
    (fun _ j => F (y j)-F x)
    (y:=fun i j => distH h (a i) (y j)) (t:=fun i j => distH h (b i) (y j))
    (a:=fun i j => C (a i) (y j)) (b:=fun i j => C (b i) (y j))
    (u:=fun i => C (a i) x) (v:=fun i => C (b i) x)
    hp.nonneg hq.nonneg hq.norm H.charge H.subcritical H.error hW hB H.positive hr
    (ha x) (hb x) ?_ ?_
    (fun i => H.potential _ (ma i) _ mx) (fun i => H.potential _ (mb i) _ mx)
    (fun i j => H.potential _ (ma i) _ (my j))
    (fun i j => H.potential _ (mb i) _ (my j))
    (fun i j => (distH_lip _ _ _ _).trans (hl j))
    (fun i j => (distH_lip _ _ _ _).trans (hl j))
    (fun i => H.centre _ (ma i) _ (mb i)) (fun _ j => H.centre _ mx _ (my j))
    (fun i j => H.kernel _ (ma i) _ (mb i) _ mx _ (my j))
  · intro i; simp_rw [distH_symm h (a i)]; exact hy _
  · intro i; simp_rw [distH_symm h (b i)]; exact hy _

/-- An edge averaged over initial point and internal jitter. -/
def spreadError (μ : Measure V) (F : G → StrongDual ℝ V) (p : I → ℝ) (q : J → ℝ)
    (x : I → G) (a : G) (b : J → G) :=
  mix q fun j => edgeError μ F p (fun i => x i + a) (fun i => x i + b j)

lemma spreadError_mem (μ : Measure V) [IsGaussian μ] (F : G → StrongDual ℝ V)
    (p : I → ℝ) (q : J → ℝ) (x : I → G) (a : G) (b : J → G) :
    MemLp (spreadError μ F p q x a b) 2 μ :=
  mix_mem q fun _ => edgeError_mem μ F _ _ _

omit [BorelSpace V] in
lemma spreadError_swap (μ : Measure V) (F : G → StrongDual ℝ V)
    (p : I → ℝ) (q : J → ℝ) (x : I → G) (a : G) (b : J → G) :
    spreadError μ F p q x a b =
    mix p fun i => edgeError μ F q (fun _ => x i+a) (fun j => x i+b j) := by
  funext z
  simp only [spreadError, edgeError, mix, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem LogPatch.oriented_pair {J' : Type*} [Fintype J'] {q' : J' → ℝ}
    (H : LogPatch μ F S C α E h) (hp : Weights p) (hq : Weights q) (hq' : Weights q')
    (hW : 0 ≤ W) (hB : 0 ≤ B) (hr : h ≤ r)
    {x : I → G} {a a' : G} {b : J → G} {b' : J' → G}
    (hx : Spread p x h W) (hy : Spread q' b' h (B/r^2))
    (ma : ∀ i, x i + a ∈ S) (mb : ∀ i j, x i + b j ∈ S)
    (ma' : ∀ i, x i + a' ∈ S) (mb' : ∀ i j, x i + b' j ∈ S)
    (hl : ∀ j, ‖b' j - a'‖ ≤ 2*r) :
    |dot μ (spreadError μ F p q x a b) (spreadError μ F p q' x a' b')| ≤
      pairConst α E W B * r^2 := by
  rw [spreadError_swap μ F p q' x a' b']
  unfold spreadError
  rw [dot_mix_mix q p (fun _ => edgeError_mem μ F _ _ _) (fun _ => edgeError_mem μ F _ _ _)]
  refine mix_abs hq (fun j => mix_abs hp fun i => ?_)
  refine H.edge_short hp hq' hW hB hr (hx.shift a) (hx.shift (b j)) ?_ ma
    (fun t => mb t j) (ma' i) (mb' i) ?_
  · simpa only [add_comm _ (x i)] using hy.shift (x i)
  · intro l
    rw [add_sub_add_left_eq_sub]
    exact hl l

end Debye.Recovery
