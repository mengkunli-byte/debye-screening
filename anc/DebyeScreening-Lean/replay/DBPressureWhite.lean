import DBPressureShift
import DBRawWhite
import DBUvSource

/-! A common independent random harmonic perturbation at every cutoff.
It is the difference of two copies of the same process; the angle too
is shared by every mark in a sample. -/
open MeasureTheory Filter Topology Set
noncomputable section

namespace Debye.Press
open Energy Grid
variable {Ω Ψ Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ] [MeasurableSpace Ξ]
   {μ : Measure Ω} {ν : Measure Ψ} {ρ : Measure Ξ} {q : Square} {d : ℝ}
   {X : Ω → Probe → ℝ} {Y : Ψ → Probe → ℝ}

def difference (T : Ξ → Plane → ℝ) (r : Ξ × Ξ) (x : Plane) := T r.1 x - T r.2 x

def Coupled (q : Square) (μ : Measure Ω) (X : Ω → Probe → ℝ)
    (ν : Measure Ψ) (Y : Ψ → Probe → ℝ) (ρ : Measure Ξ) (T : Ξ → Plane → ℝ) :=
  ∀ (a : ℝ), 0 < a → ∀ (n : ℕ) (s : Fin n → Bool) (x : Fin n → Plane),
    (∀ i, x i ∈ q.core a) →
    (∫ ω, phase (∑ i, charge (s i) * Y ω (.circle (x i) a)) ∂ν) =
      ∫ r : (Ξ × Ξ) × Ω, phase (∑ i, charge (s i) *
        (X r.2 (.circle (x i) a) + difference T r.1 (x i))) ∂(ρ.prod ρ).prod μ

lemma reading_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (v : Probe → E) (p : Fin k → Probe) (c : Fin k → ℝ) :
    ‖∑ i,c i • (Real.sqrt 2)⁻¹ • v (p i)‖ ^ 2 =
      (‖∑ i,c i • v (p i)‖^2) / 2 := by
  simp_rw [smul_comm _ (Real.sqrt 2)⁻¹,← Finset.smul_sum]
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
    Real.sq_sqrt (by norm_num)]
  ring

lemma reading_pair {D N : Probe → H q.inside} (hD : Rep .D q d D) (hN : Rep .N q d N)
    {k : ℕ} {p : Fin k → Probe} (s : Fin k → Bool)
    (hu : ∀ i, (p i).read q 1 = 1) :
    let c := fun i => charge (s i)
    let A := fun r : Fin k → ℝ =>
      (Real.exp (-‖∑ i,r i • (Real.sqrt 2)⁻¹ • (N (p i) - D (p i))‖^2/2) : ℂ)
        * angleFactor .N q p r
    (Real.exp (-‖∑ i,c i • N (p i)‖^2/2) : ℂ) * angleFactor .N q p c =
      A c * A (-c) * ((Real.exp (-‖∑ i,c i • D (p i)‖^2/2) : ℂ) * angleFactor .D q p c) := by
  intro c A
  have ha (r : Fin k → ℝ) : angleFactor .N q p r = angleChar (∑ i,r i) := by
    simp [angleFactor,hu,angleChar]
  by_cases hc : ∑ i,c i = 0
  · have hz := neutral_split hD hN p c (by simp [hu,hc])
    have he := reading_sq (fun p => N p - D p) p c
    simp only [A,ha,Pi.neg_apply,neg_smul,Finset.sum_neg_distrib,hc,neg_zero,angleChar_zero,
      mul_one,norm_neg,show angleFactor .D q p c = 1 by simp [angleFactor],
      ← Complex.ofReal_mul,← Real.exp_add,hz,he]
    congr 2
    ring
  · have hz : angleFactor .N q p c = 0 := (ha c).trans (angle_sum s hc)
    simp [A,hz]

abbrev Noise (q : Square) := (H q.inside → ℝ) × ℝ

theorem couple (hd : 0 < d) (hx : GaussianBox .D q d μ X)
    (hy : GaussianBox .N q d ν Y) :
    ∃ (ρ : Measure (Noise q)) (T : Noise q → Plane → ℝ),
      IsProbabilityMeasure ρ ∧ Measurable (Function.uncurry T) ∧ Coupled q μ X ν Y ρ T := by
  choose D hD using represent .D q hd
  choose N hN using represent .N q hd
  let : MeasurableSpace (H q.inside) := borel _
  let : BorelSpace (H q.inside) := ⟨rfl⟩
  have := second q.inside
  obtain ⟨h,hm,he⟩ := shift_exists hD hN hd
  obtain ⟨m,_,hw⟩ := Iso.white_exists (H q.inside)
  obtain ⟨F,hF,hj⟩ := hw.joint
  let T := fun (r : Noise q) (x : Plane) => F (r.1, (Real.sqrt 2)⁻¹ • h x) + r.2
  refine ⟨m.prod angleLaw,T,inferInstance,?_,?_⟩
  · exact (hF.comp (measurable_fst.fst.prodMk
      ((measurable_const (a:=(Real.sqrt 2)⁻¹)).smul (hm.comp measurable_snd)))).add measurable_fst.snd
  intro a ha n s x hi
  let p := fun i => Probe.circle (x i) a
  let c := fun i => charge (s i)
  let V := fun (p:Probe) => (Real.sqrt 2)⁻¹ • ((show H q.inside from N p) - (show H q.inside from D p))
  have hu : ∀ i, (p i).read q 1 = 1 := fun i => circle_unit ha (hi i)
  have hr (r : Noise q) (i : Fin n) : T r (x i) = Iso.reading .N q V F r (p i) := by
    unfold T Iso.reading Iso.angular V
    rw [he ha (hi i),hu]
    simp [p]
  let B := fun (r : Fin n → ℝ) (z:Noise q) => phase (∑ i, r i * T z (x i))
  have char (r : Fin n → ℝ) : (∫ z, B r z ∂m.prod angleLaw) =
      (Real.exp (-‖∑ i,r i • V (p i)‖^2 / 2):ℂ) * angleFactor .N q p r := by
    simp only [B,hr]
    exact Iso.reading_char hw .N q V hj p r
  have step (r : (Noise q × Noise q) × Ω) :
      phase (∑ i,c i * (X r.2 (p i) + difference T r.1 (x i))) =
        (B c r.1.1 * B (-c) r.1.2) * phase (∑ i,c i * X r.2 (p i)) := by
    simp only [B,← phase_add,← Finset.sum_add_distrib,difference,Pi.neg_apply]
    exact congrArg phase (Finset.sum_congr rfl fun i _ => by ring)
  change (∫ ω,phase (∑ i,c i * Y ω (p i)) ∂ν) =
    ∫ r,phase (∑ i, c i * (X r.2 (p i) + difference T r.1 (x i)))
      ∂((m.prod angleLaw).prod (m.prod angleLaw)).prod μ
  simp_rw [step]
  have := hx.1
  rw [integral_prod_mul (fun t : Noise q × Noise q => B c t.1 * B (-c) t.2)
       (fun z => phase (∑ i,c i * X z (p i))),
       integral_prod_mul (B c) (B (-c)),char,char]
  obtain ⟨u,lu,eq⟩ := hx.2.2.2 n p c
  obtain ⟨v,lv,eq'⟩ := hy.2.2.2 n p c
  rw [eq,eq',lu.unique (read_lub hd hD p c),lv.unique (read_lub hd hN p c)]
  exact reading_pair hD hN s hu

end Debye.Press
