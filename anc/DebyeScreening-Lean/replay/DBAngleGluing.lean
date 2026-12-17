import DBAngleGate

/-! Three finite-cutoff comparisons. For the Dirichlet comparison the
outer integral loses only the two-sided strip at the inside vessel's rim,
since test functions in the smaller vessel vanish on exterior circles. -/
open MeasureTheory Finset Set Filter
open scoped Classical
noncomputable section
namespace Debye.Angular
variable {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {μ : Measure Ω} {X : Ω → Probe → ℝ} {ν : Measure Ψ} {Y : Ψ → Probe → ℝ}
    {Q R : Square} {b c : Wall} {d ε : ℝ} {j : ℤ} {p q : Frame}
    {S T U : Set Plane} {a r : Plane → ℝ}

def Outer (Q R : Square) : Prop := Q.radius + ‖Q.center - R.center‖ ≤ R.radius

lemma Outer.core (h : Outer Q R) (ε : ℝ) : Q.core ε ⊆ R.core ε := by
  intro x hx
  change ‖x-Q.center‖ + ε < Q.radius at hx
  change ‖x-R.center‖ + ε < R.radius
  unfold Outer at h
  linarith [norm_sub_le_norm_sub_add_norm_sub x Q.center R.center]

lemma Outer.inside (h : Outer Q R) : Q.inside ⊆ R.inside := by
  simpa only [Square.core,Square.inside,add_zero] using h.core 0

lemma Outer.refl (Q : Square) : Outer Q Q := by simp [Outer]

lemma Outer.eventually (Q : Square) : ∀ᶠ R in Square.exhaust, Outer Q R := by
  filter_upwards [Square.large (Q.radius+‖Q.center‖)] with R hR
  unfold Square.clearance at hR
  unfold Outer
  linarith [norm_sub_le Q.center R.center]

lemma meas (Q : Square) (ε : ℝ) : MeasurableSet (Q.core ε) :=
  (isOpen_lt (by fun_prop) continuous_const).measurableSet

lemma Cuts.refl (b : Wall) (Q : Square) : Cuts b Q b Q :=
  ⟨id,fun _ => id,fun _ => Subset.rfl⟩

lemma Cuts.free (b : Wall) (Q : Square) : Cuts .N Q b Q :=
  ⟨by simp,fun _ _ h => by contradiction,fun _ => Energy.region_contains ..⟩

lemma Cuts.ground (b : Wall) (Q : Square) : Cuts b Q .D Q :=
  ⟨fun _ => rfl,fun _ h _ => h rfl,fun h => (h rfl).elim⟩

lemma Cuts.expand (ho : Outer Q R) : Cuts .N Q .N R :=
  ⟨id,fun _ _ h => by contradiction,fun _ => ho.inside⟩

lemma Cuts.reduce (ho : Outer Q R) : Cuts .D R .D Q :=
  ⟨id,fun _ h _ => (h rfl).trans ho.inside,fun h => (h rfl).elim⟩

lemma circle_fits (b c : Wall) {x : Plane} (he : 0 < ε)
    (hx : x ∈ Q.core ε) (hy : x ∈ R.core ε) :
    Fits b Q c R (Frame.unit (.circle x ε)) (Frame.unit (.circle x ε)) 1 := by
  constructor <;> simp [compatible,Frame.linear,Probe.read,hx,hy,he,Real.circleAverage_const]

lemma empty_fits (b c : Wall) (Q R : Square) : Fits b Q c R .empty .empty 0 := by
  constructor <;> simp [compatible,Frame.linear]

lemma shared_order (hg : GaussianBox b Q d μ X) (hh : GaussianBox c R d ν Y)
    (hd : 0 < d) (he : 0 < ε) (H : Cuts b Q c R) (ht : Fits b Q c R p q j)
    (ha : Profile a) (hb : Profile r) (har : ∀ y, |a y| ≤ r y)
    (h : Q.core ε ⊆ R.core ε) :
    average μ (potential (Q.core ε) ε a X) (cosRead p X) ≤
    average ν (potential (Q.core ε) ε r Y) (cosRead q Y) := by
  have := Q.core_finite ε
  refine gated_order hg hh hd he H ht (meas ..) (meas ..) (meas Q ε)
    Subset.rfl Subset.rfl ?_ ha hb har
  intro y
  by_cases hy : y ∈ Q.core ε
  · simpa only [gate,hy,ite_true] using
      (show ∃ j,Fits b Q c R (Frame.unit (.circle y ε)) (Frame.unit (.circle y ε)) j from
        ⟨1,circle_fits b c he hy (h hy)⟩)
  exact ⟨0,by simpa only [gate,hy,ite_false] using empty_fits b c Q R⟩

lemma exterior (x : Plane) (he : 0 < ε) (hy : x ∈ R.core ε)
    (hx : x ∉ Q.core (-ε)) :
    Fits .D R .D Q (Frame.unit (.circle x ε)) .empty 0 := by
  refine ⟨fun h => (h rfl).elim,fun h => (h rfl).elim,?_⟩
  intro u hu
  simp only [Frame.linear,Frame.unit_apply,Frame.empty_apply, Probe.read,he,hy,true_and,ite_true]
  apply Real.circleAverage_const_on_circle
  intro z hz
  have hi : ‖(z.re,z.im)-x‖ ≤ ε := by
    have h := (Metric.mem_sphere.mp hz).trans (abs_of_pos he)
    rw [dist_eq_norm] at h
    rw [Prod.norm_def]
    exact max_le ((Complex.abs_re_le_norm _).trans_eq h) ((Complex.abs_im_le_norm _).trans_eq h)
  by_contra hm
  have hj : (z.re,z.im) ∈ Q.inside := hu rfl (subset_tsupport u.1 hm)
  change ‖(z.re,z.im)-Q.center‖ < Q.radius at hj
  apply hx
  change ‖x-Q.center‖ + -ε < Q.radius
  linarith [norm_sub_le_norm_sub_add_norm_sub x (z.re,z.im) Q.center,norm_sub_rev x (z.re,z.im)]

def guarded (Q R : Square) (ε : ℝ) : Set Plane :=
  R.core ε \ (Q.core (-ε) \ Q.core ε)

lemma guard_order (hg : GaussianBox .D R d μ X) (hh : GaussianBox .D Q d ν Y)
    (hd : 0 < d) (he : 0 < ε) (ho : Outer Q R) (ht : Fits .D R .D Q p q j)
    (ha : Profile a) (hpos : ∀ y,0 ≤ a y) :
    average μ (potential (guarded Q R ε) ε a X) (cosRead p X) ≤
    average ν (potential (Q.core ε) ε a Y) (cosRead q Y) := by
  have := R.core_finite ε
  refine gated_order hg hh hd he (Cuts.reduce ho) ht
    ((meas R ε).diff ((meas Q (-ε)).diff (meas Q ε))) (meas Q ε) (meas R ε)
    sdiff_subset (ho.core ε) ?_ ha ha (fun y => (abs_of_nonneg (hpos y)).le)
  intro y
  by_cases hy : y ∈ Q.core ε
  · have hz : y ∈ guarded Q R ε := ⟨ho.core _ hy, fun h => h.2 hy⟩
    exact ⟨1,by simpa only [gate,hy,hz,ite_true] using circle_fits .D .D he (ho.core _ hy) hy⟩
  by_cases hz : y ∈ guarded Q R ε
  · exact ⟨0,by simpa only [gate,hz,hy,ite_true,ite_false] using exterior y he hz.1 (Q:=Q) (fun h => hz.2 ⟨h,hy⟩)⟩
  exact ⟨0,by simpa only [gate,hy,hz,ite_false] using empty_fits .D .D R Q⟩


lemma Profile.gate (h : Profile a) (hs : MeasurableSet S) : Profile (S.indicator a) := by
  obtain ⟨C,hC⟩ := h.bdd
  refine ⟨h.meas.indicator hs,C,fun x => ?_⟩
  by_cases hx : x ∈ S
  · simpa only [indicator_of_mem hx] using hC x
  rw [indicator_of_notMem hx,abs_zero]
  exact (abs_nonneg _).trans (hC x)

lemma increase (hg : GaussianBox b Q d μ X) (hh : GaussianBox c R d ν Y)
    (hd : 0 < d) (he : 0 < ε) (H : Cuts b Q c R) (ht : Fits b Q c R p q j)
    (ha : Profile a) (hpos : ∀ y,0 ≤ a y)
    (h : Q.core ε ⊆ R.core ε) :
    average μ (potential (Q.core ε) ε a X) (cosRead p X) ≤
    average ν (potential (R.core ε) ε a Y) (cosRead q Y) := by
  have h₁ := shared_order hg hh hd he H ht ha ha (fun y => (abs_of_nonneg (hpos y)).le) h
  have h₂ := shared_order hh hh hd he (Cuts.refl c R)
    (Fits.mk ht.right ht.right (fun _ _ => rfl))
    (ha.gate (meas Q ε)) ha (fun y => by
      by_cases hy : y ∈ Q.core ε
      · rw [indicator_of_mem hy,abs_of_nonneg (hpos y)]
      rw [indicator_of_notMem hy,abs_zero]
      exact hpos y) Subset.rfl
  have h₃ : potential (R.core ε) ε ((Q.core ε).indicator a) Y = potential (Q.core ε) ε a Y := by
    funext x
    rw [potential,potential]
    have hi (y : Plane) : (Q.core ε).indicator a y * Real.cos (Y x (.circle y ε)) =
        (Q.core ε).indicator (fun z => a z * Real.cos (Y x (.circle z ε))) y := by
      by_cases hy : y ∈ Q.core ε <;> simp [hy]
    simp_rw [hi]
    rw [setIntegral_indicator (meas Q ε), inter_eq_self_of_subset_right h]
  rw [h₃] at h₂
  exact h₁.trans h₂
end Debye.Angular
#print axioms Debye.Angular.increase
#print axioms Debye.Angular.guard_order
