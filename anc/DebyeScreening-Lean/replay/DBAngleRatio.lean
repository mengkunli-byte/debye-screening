import DBAngleClosure

/-! Ginibre comparison with integrable activations assembled on a common
finite-measure index space, e.g. all possible interior circles. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Angular
variable {Ω Ψ I : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ] [MeasurableSpace I]
    {μ : Measure Ω} {X : Ω → Probe → ℝ} {ν : Measure Ψ} {Y : Ψ → Probe → ℝ}
    {Q R : Square} {b c : Wall} {d : ℝ} {j : ℤ} {p q : Frame}
    {A B : I → Frame} {a r : I → ℝ} {s : I → ℤ} {m : Measure I} [IsFiniteMeasure m]

def cosRead (p : Frame) (X : Ω → Probe → ℝ) (x : Ω) := Real.cos (p.apply (X x))

def amp (a : I → ℝ) (A : I → Frame) (X : Ω → Probe → ℝ) (i : I) (x : Ω) :=
  a i * cosRead (A i) X x

def pressure (m : Measure I) (a : I → ℝ) (A : I → Frame) (X : Ω → Probe → ℝ) (x : Ω) :=
  ∫ i, amp a A X i x ∂m

structure Bounded (a : I → ℝ) (A : I → Frame) (X : Ω → Probe → ℝ) : Prop where
  meas : Measurable (Function.uncurry (amp a A X))
  bdd : ∃ C, ∀ i x, ‖amp a A X i x‖ ≤ C

lemma Bounded.int (h : Bounded a A X) (x : Ω) : Integrable (fun i => amp a A X i x) m := by
  obtain ⟨C,hC⟩ := h.bdd
  exact (integrable_const C).mono'
    (h.meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun i => hC i x)

lemma Bounded.exp_int (h : Bounded a A X) [IsProbabilityMeasure μ] :
    Integrable (fun x => Real.exp (pressure m a A X x)) μ := by
  obtain ⟨C,hC⟩ := h.bdd
  have hm : Measurable (pressure m a A X) := h.meas.stronglyMeasurable.integral_prod_left'.measurable
  refine (integrable_const (Real.exp (m.real Set.univ * C))).mono'
    hm.exp.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  apply (le_abs_self _).trans
  simpa only [integral_const,smul_eq_mul,Real.norm_eq_abs,pressure] using
    norm_integral_le_of_norm_le (μ:=m) (f:=fun i => amp a A X i x)
      (integrable_const C) (ae_of_all _ fun i => hC i x)

lemma cosRead.meas (p : Frame) (hx : Measurable X) : Measurable (cosRead p X) :=
  (p.meas hx).cos

omit [MeasurableSpace Ω] in
lemma cosRead.norm (p : Frame) (X : Ω → Probe → ℝ) (x : Ω) : ‖cosRead p X x‖ ≤ 1 :=
  Real.abs_cos_le_one _

lemma int_cos [IsProbabilityMeasure μ] {t : Ω → ℝ} (hx : Measurable X)
    (ht : Integrable (fun x => Real.exp (t x)) μ) (p : Frame) :
    Integrable (fun x => cosRead p X x * Real.exp (t x)) μ := by
  refine ht.mono ((cosRead.meas p hx).aestronglyMeasurable.mul ht.1) ?_
  exact ae_of_all _ fun x => by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (cosRead.norm ..)

def average (μ : Measure Ω) (t f : Ω → ℝ) : ℝ :=
  (∫ x, f x * Real.exp (t x) ∂μ) / (∫ x,Real.exp (t x) ∂μ)

lemma gap [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {t : Ω → ℝ} {u : Ψ → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (ht : Integrable (fun x => Real.exp (t x)) μ)
    (hu : Integrable (fun y => Real.exp (u y)) ν)
    (h : 0 ≤ ∫ z, (cosRead q Y z.2 - cosRead p X z.1) *
      Real.exp (t z.1 + u z.2) ∂(μ.prod ν)) :
    average μ t (cosRead p X) ≤ average ν u (cosRead q Y) := by
  rw [average,average, div_le_div_iff₀ (integral_exp_pos ht) (integral_exp_pos hu)]
  have he (z : Ω × Ψ) :
      (cosRead q Y z.2 - cosRead p X z.1) * Real.exp (t z.1 + u z.2) =
      Real.exp (t z.1) * (cosRead q Y z.2 * Real.exp (u z.2)) -
        (cosRead p X z.1 * Real.exp (t z.1)) * Real.exp (u z.2) := by
    rw [Real.exp_add];ring
  simp_rw [he] at h
  rw [integral_sub (ht.mul_prod (int_cos hy hu q)) ((int_cos hx ht p).mul_prod hu),
    integral_prod_mul (fun x => Real.exp (t x)) (fun y => cosRead q Y y * Real.exp (u y)),
    integral_prod_mul (fun x => cosRead p X x*Real.exp (t x)) (fun y => Real.exp (u y)),sub_nonneg] at h
  exact h.trans_eq (mul_comm _ _)

theorem order (hg : GaussianBox b Q d μ X) (hh : GaussianBox c R d ν Y)
    (hd : 0 < d) (H : Cuts b Q c R) (ht : Fits b Q c R p q j)
    (h : ∀ i, Fits b Q c R (A i) (B i) (s i))
    (ha : Bounded a A X) (hr : Bounded r B Y) (har : ∀ i, |a i| ≤ r i)
    (m : Measure I) [IsFiniteMeasure m] :
    average μ (pressure m a A X) (cosRead p X) ≤
    average ν (pressure m r B Y) (cosRead q Y) := by
  have := hg.1
  have := hh.1
  let g := fun i z => amp a A X i (Prod.fst z) + amp r B Y i (Prod.snd z)
  have hm : Measurable (Function.uncurry g) :=
    (ha.meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add
      (hr.meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have he (z : Ω × Ψ) : pressure m a A X z.1 + pressure m r B Y z.2 = ∫ i, g i z ∂m :=
    (integral_add (ha.int z.1) (hr.int z.2)).symm
  apply gap hg.2.1 hh.2.1 ha.exp_int hr.exp_int
  simp_rw [he]
  obtain ⟨C,hC⟩ := ha.bdd
  obtain ⟨D,hD⟩ := hr.bdd
  refine exp_positive hm (B:=C+D)
    (fun i z => (norm_add_le _ _).trans (add_le_add (hC _ _) (hD _ _)))
    (((cosRead.meas q hh.2.1).comp measurable_snd).sub
      ((cosRead.meas p hg.2.1).comp measurable_fst))
    (A:=1+1) (fun z => (norm_sub_le _ _).trans (add_le_add (cosRead.norm ..) (cosRead.norm ..)))
    ?_ m
  intro n y
  have hf : ∀ i : Fin (n+1), Fits b Q c R ((Fin.cons p (A ∘ y) : Fin (n+1) → Frame) i)
      ((Fin.cons q (B ∘ y) : Fin (n+1) → Frame) i) ((Fin.cons j (s ∘ y) : Fin (n+1) → ℤ) i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using ht
    simpa using h (y i)
  have hw : ∀ i : Fin (n+1), |(Fin.cons (-1:ℝ) (a ∘ y) : Fin (n+1) → ℝ) i| ≤ (Fin.cons (1:ℝ) (r ∘ y) : Fin (n+1) → ℝ) i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    simpa using har (y i)
  have hy := finite_product hg hh hd H hf _ _ hw
  simpa only [func,Fin.prod_univ_succ,Fin.cons_succ,Fin.cons_zero,neg_one_mul,one_mul,
    Pi.sub_apply,Function.comp_apply,cosRead,g,amp,neg_add_eq_sub] using hy
end Debye.Angular
