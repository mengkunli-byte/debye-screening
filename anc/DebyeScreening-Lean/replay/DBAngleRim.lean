import DBAngleError

/-! Uniform convergence of the volume terms when both the mark and activity
are clipped to an inner collar. -/
open MeasureTheory Filter Topology Set Finset
open scoped Classical
noncomputable section
namespace Debye.Angular
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}
    {V : Ω → Weight → ℂ} {Q R : Square} {b : Wall} {d ε z M : ℝ}
    {k : ℕ} {w : Fin k → Weight}

def constSignal (d ε z : ℝ) := fun _ : Plane => ε^(-d)*z

lemma const_prof (d ε z : ℝ) : Profile (constSignal d ε z) :=
  ⟨measurable_const,|ε^(-d)*z|,fun _ => le_rfl⟩

def t (R : Square) (d ε z : ℝ) (X : Ω → Probe → ℝ) :=
  potential (R.core ε) ε (constSignal d ε z) X

def r (b : Wall) (Q R : Square) (d ε z : ℝ) (X : Ω → Probe → ℝ) :=
  if b = .D then potential (guarded Q R ε) ε (constSignal d ε z) X else t R d ε z X

omit [MeasurableSpace Ω] in
lemma t_eq (R : Square) (d z : ℝ) (he : 0 < ε) (X : Ω → Probe → ℝ) :
    t R d ε z X =
      potential (R.core ε) ε ((Drive.full R z).scaled d ε) X := by
  ext x
  apply setIntegral_congr_fun (meas ..)
  intro y hy
  have hy' : y ∈ R.inside := by
    change ‖y-R.center‖+ε < R.radius at hy
    change ‖y-R.center‖ < R.radius
    linarith
  simp [Drive.full,Drive.scaled,Drive.signal,Drive.single,constSignal,Square.window,hy']

lemma t_int (hg : GaussianBox b R d μ X) (he : 0 < ε) (z : ℝ) :
    Integrable (fun x => Real.exp (t R d ε z X x)) μ :=
  pot_int hg he (meas ..) Set.Subset.rfl (const_prof ..)

lemma r_int (hg : GaussianBox b R d μ X) (he : 0 < ε) (z : ℝ) (Q : Square) :
    Integrable (fun x => Real.exp (r b Q R d ε z X x)) μ := by
  unfold r
  split
  · exact pot_int hg he ((meas R ε).diff ((meas Q (-ε)).diff (meas Q ε)))
      sdiff_subset (const_prof ..)
  exact t_int hg he z

lemma pot_meas (hg : GaussianBox b R d μ X) (he : 0 < ε) (z : ℝ) (S : Set Plane) :
    Measurable (potential S ε (constSignal d ε z) X) := by
  have h : Measurable (fun a : Ω × Plane =>
      constSignal d ε z a.2 * Real.cos (X a.1 (.circle a.2 ε))) :=
    measurable_const.mul (hg.2.2.1 ε he).cos
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict S)).measurable

lemma prod_meas (hg : GaussianBox b R d μ X) (he : 0 < ε) (Q : Square)
    (s : Fin k → Bool) (w : Fin k → Weight) : Measurable (product Q d ε s w X) := by
  apply (marks_meas s w).comp (g:=Marks.obs s w) (f:=cut Q d ε ∘ X)
  apply Measurable.prodMk (Measurable.of_eval fun f =>
    (measurable_pi_apply (Probe.test f)).comp hg.2.1)
  refine Measurable.of_eval ?_
  intro v
  have hm : Measurable (fun a : Ω × Plane =>
      v.toFun a.2 * phase (X a.1 (.circle a.2 ε))) := by
    exact (v.meas.comp measurable_snd).mul
      ((show Continuous phase by unfold phase; fun_prop).measurable.comp (hg.2.2.1 _ he))
  exact (show Measurable (fun _ : Ω => ε ^ (-d)) from measurable_const).smul
    (hm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Q.core ε))).measurable

def delta (Q : Square) (d ε M : ℝ) := ε^(1-d)*(width Q*M)

lemma t_control (hg : GaussianBox b R d μ X) (he : 0 < ε) (hs : ε < Q.radius)
    (hz : |z| ≤ M) (x : Ω) :
    |r b Q R d ε z X x - t R d ε z X x| ≤ delta Q d ε M := by
  unfold r
  split
  · refine pot_bound hg he hs (const_prof ..) ?_ x
    intro y
    rw [constSignal,abs_mul,abs_of_pos (Real.rpow_pos_of_pos he _)]
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  have := width_nonneg Q
  have := (abs_nonneg _).trans hz
  rw [sub_self,abs_zero]
  unfold delta
  positivity

lemma prod_control (hg : GaussianBox b R d μ X) (he : 0 < ε) (hs : ε < Q.radius)
    (ho : Outer Q R) (s : Fin k → Bool) (h : ∀ i y, y ∉ Q.inside → w i y = 0)
    (hM : ∀ i y, ‖w i y‖ ≤ M) (hd : 0 ≤ delta Q d ε M) (h1 : delta Q d ε M ≤ 1) (x : Ω) :
    |product Q d ε s w X x - product R d ε s w X x| ≤
      delta Q d ε M * (2^k-1) * Real.exp (totalMark w (cut R d ε (X x))) := by
  let a : Square → Fin k → ℂ := fun T i => signed (regularized T d ε (w i) (X x)) (s i)
  have hi (i) : ‖a Q i - a R i‖ ≤ delta Q d ε M := by
    have heq : a Q i - a R i = signed (regularized Q d ε (w i) (X x) -
        regularized R d ε (w i) (X x)) (s i) := by cases e : s i <;> simp [a,e,signed]
    rw [heq,signed_norm]
    exact reg_bound hg he hs ho (h i) (hM i) x
  have hj := prod_diff hd h1 univ _ _ hi
  refine (Complex.abs_re_le_norm ((∏ i,a Q i)-(∏ i,a R i))).trans ?_ |>.trans' ?_
  · simpa only [totalMark,Real.exp_sum,absoluteMark,a,signed_norm,cut,card_univ,
      Fintype.card_fin] using hj
  · rw [Complex.sub_re]
    exact le_rfl

end Debye.Angular
