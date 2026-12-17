import DBMeshLaw
import DBRealLimit

/-! First take the mesh limit at fixed vessel, then exhaust the plane.
No joint mesh/volume estimate is needed. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye

variable {α : Type} {l : Filter α} {v : α → Law} {μ : Law}
variable {d z bK : ℝ} {ν : Square → Law}

def MeshD (d z bK : ℝ) (ν : Square → Law) : Prop :=
  ∀ q, RealLimit atTop (Grid.dirichlet d z bK q) (ν q)

def Square.centered (R : ℝ) : Square :=
  ⟨0, max 1 R, lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩

theorem Square.centered_exhaust : Tendsto centered atTop exhaust := by
  rw [exhaust, tendsto_comap_iff]
  apply tendsto_atTop.2
  intro r
  filter_upwards [eventually_ge_atTop r] with x hx
  simp only [Function.comp_apply,centered,clearance,norm_zero,sub_zero]
  exact hx.trans (le_max_right _ _)

/-- Mesh reflection is exact only on symmetric boxes. FDD convergence
along the full exhaustion lets us pass to such a cofinal net. -/
theorem MeshD.reflection [hν : ∀ q, IsProbabilityMeasure (ν q)] [IsProbabilityMeasure μ]
    (hv : MeshD d z bK ν) (hd : 0 < d) (h : Joint .D ν μ) : OS.RP μ := by
  have hp0 : ∀ r, IsProbabilityMeasure ((ν ∘ Square.centered) r) := fun r => hν _
  refine (h.realLimit.precomp Square.centered_exhaust).RP ?_
  apply Eventually.of_forall
  intro r
  have hp : ∀ N, IsProbabilityMeasure (Grid.dirichlet d z bK (Square.centered r) N) :=
    Grid.dirichlet_prob hd _ _ _
  exact (hv (Square.centered r)).RP (Eventually.of_forall (Grid.dirichlet_rp hd _ _ _ rfl))

theorem RealLimit.cylinder (h : RealLimit l v μ) {F : Sample → ℝ}
    (hf : Cylinder RealField F) {A : ℝ} (ha : 0 ≤ A) (hb : ∀ a, |F a| ≤ A) :
    Tendsto (fun i => ∫ x, F x ∂v i) l (𝓝 (∫ x, F x ∂μ)) := by
  let φ (x : ℝ) := min A (max (-A) x)
  have hc : Continuous φ := by unfold φ; fun_prop
  have hφ : ∀ x, |φ x| ≤ A := fun x =>
    abs_le.mpr ⟨le_min (neg_le_self ha) (le_max_left _ _), min_le_left _ _⟩
  have he : (fun a => φ (F a)) = F := by
    ext a
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hb a)
    exact (show min A (max (-A) (F a)) = F a by rw [max_eq_right h₁,min_eq_right h₂])
  rw [← he]
  obtain ⟨I,hI,p,g,hg,rfl⟩ := hf
  exact h I p (φ ∘ g) (hc.comp hg) ⟨A,fun x => hφ _⟩

theorem Cylinder.of_box {q : Square} {F : Sample → ℝ} (hf : Cylinder (boxLocal q) F) :
    Cylinder RealField F := by
  obtain ⟨I,hI,p,g,hg,rfl⟩ := hf
  exact ⟨I,hI,fun i => (p i).1,g,hg,rfl⟩

theorem RealLimit.covariance (h : RealLimit l v μ) {F G : Sample → ℝ}
    (hf : Cylinder RealField F) (hg : Cylinder RealField G) {A B : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hF : ∀ a, |F a| ≤ A) (hG : ∀ a, |G a| ≤ B) :
    Tendsto (fun i => covar (v i) F G) l (𝓝 (covar μ F G)) := by
  have hz : Cylinder RealField (fun a => F a * G a) :=
    hf.binary hg (p:=fun x => x.1 * x.2) (by fun_prop)
  have hprod : ∀ a, |F a * G a| ≤ A * B := fun a => by
    rw [abs_mul]
    exact mul_le_mul (hF a) (hG a) (abs_nonneg _) ha
  exact (h.cylinder hz (mul_nonneg ha hb) hprod).sub
    ((h.cylinder hf ha hF).mul (h.cylinder hg hb hG))

/-- Signed covariance of bounded real functions on the local cylinder σ-fields. -/
def OnBoxes (μ : Law) (q r : Square) (B : ℝ) : Prop :=
  ∀ F G : Sample → ℝ, ∀ M N : ℝ, 0 ≤ M → 0 ≤ N →
    Measurable[obsSpace (boxLocal q)] F → Measurable[obsSpace (boxLocal r)] G →
    (∀ a, |F a| ≤ M) → (∀ a, |G a| ≤ N) → |covar μ F G| ≤ B*M*N

def MeshBudget (d z bK : ℝ) (q r : Square) (B : ℝ) : Prop :=
  ∀ F G : Sample → ℝ, ∀ M N : ℝ, 0 ≤ M → 0 ≤ N →
    Cylinder (boxLocal q) F → Cylinder (boxLocal r) G →
    (∀ a, |F a| ≤ M) → (∀ a, |G a| ≤ N) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ Q in Square.exhaust, ∀ᶠ j in atTop,
      |covar (Grid.dirichlet d z bK Q j) F G| ≤ B*M*N+ε

theorem MeshD.onBoxes [IsProbabilityMeasure μ] (hv : MeshD d z bK ν) (h : Joint .D ν μ)
    (q r : Square) (B : ℝ) (hB : MeshBudget d z bK q r B) :
    OnBoxes μ q r B := by
  intro F G M N hm hn hf hg hF hG
  refine extend_covar (X:=boxLocal q) (Y:=boxLocal r) μ (fun i => measurable_eval (i:Test)) (fun i => measurable_eval (i:Test))
    hm hn ?_ F G hf hg hF hG
  intro f g hf hg hF hG
  apply le_of_forall_pos_le_add
  intro ε hε
  refine le_of_tendsto
    (h.realLimit.covariance hf.of_box hg.of_box hm hn hF hG).abs ?_
  filter_upwards [hB f g M N hm hn hf hg hF hG ε hε] with Q hQ
  exact le_of_tendsto ((hv Q).covariance hf.of_box hg.of_box hm hn hF hG).abs hQ

end Debye
