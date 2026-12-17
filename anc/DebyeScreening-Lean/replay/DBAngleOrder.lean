import DBAngleFrame

/-! Domain monotonicity via variational test restriction. -/
open MeasureTheory Finset Set
open scoped Classical
noncomputable section
namespace Debye.Angular
open Energy
variable {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {μ : Measure Ω} {X : Ω → Probe → ℝ} {ν : Measure Ψ} {Y : Ψ → Probe → ℝ}
    {Q R : Square} {b c : Wall} {d : ℝ} {ι : Type} [Fintype ι]

structure Cuts (b : Wall) (Q : Square) (c : Wall) (R : Square) : Prop where
  dir : b = .D → c = .D
  sub : ∀ u : Test, allowed c R u → allowed b Q u
  region : c ≠ .D → energyRegion b Q ⊆ energyRegion c R

structure Fits (b : Wall) (Q : Square) (c : Wall) (R : Square)
    (f g : Frame) (q : ℤ) : Prop where
  left : compatible b Q f q
  right : compatible c R g q
  agree : ∀ u : Test, allowed c R u → f.linear Q u.1 = g.linear R u.1

lemma Cuts.norm (h : Cuts b Q c R) (hd : 0 < d) (u : Test) (hu : allowed c R u) :
    ‖vector d (energyRegion b Q) u‖^2 ≤ ‖vector d (energyRegion c R) u‖^2 := by
  have le (U V : Set Plane) (hs : U ⊆ V) :
      energy d U u ≤ energy d V u := by
    unfold energy
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ stiffness d by unfold stiffness;positivity)
    exact setIntegral_mono_set
      ((test_lp V (u.dir Test.e₁)).integrable_sq.add
        (test_lp V (u.dir Test.e₂)).integrable_sq)
      (ae_of_all _ (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (ae_of_all _ fun _ => fun h => hs h)
  rw [vector_norm hd]
  by_cases hc : c = .D
  · rw [source_energy c hd (hu hc)]
    exact le _ _ (subset_univ _)
  rw [vector_norm hd]
  exact le _ _ (h.region hc)

lemma Frame.center (f : Frame) (Q : Square) (b : Wall) (u : Test) :
    f.linear Q (centerProbe b Q u) = f.linear Q u.1 - offset b Q u * f.linear Q 1 := by
  simp only [Frame.linear,Frame.apply,read_offset,mul_sub,sum_sub_distrib]
  congr 1
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma drop_center {f : ι → Frame} {q : ι → ℤ} (h : ∀ i, compatible b Q (f i) (q i))
    (a : ι → ℝ) (ha : ∑ i,a i*(markAt b (q i):ℝ) = 0) (u : Test) :
    (∑ i, a i*(f i).linear Q (centerProbe b Q u)) = ∑ i,a i*(f i).linear Q u.1 := by
  by_cases hb : b = .D
  · simp [centerProbe,hb]
  simp only [Frame.center,mul_sub,sum_sub_distrib]
  simp_rw [mul_left_comm (a _) (offset b Q u)]
  simp only [markAt,hb,ite_false] at ha
  have hh : (∑ i,a i*(f i).linear Q 1) = 0 :=
    (sum_congr rfl fun i _ => congrArg (a i * ·) (h i hb)).trans ha
  rw [←Finset.mul_sum,hh,mul_zero,sub_zero]

lemma compare (H : Cuts b Q c R) (hd : 0 < d)
    {f g : ι → Frame} {q : ι → ℤ} (h : ∀ i, Fits b Q c R (f i) (g i) (q i))
    {v : ι → Energy.H (energyRegion b Q)} {w : ι → Energy.H (energyRegion c R)}
    (hv : ∀ i, Reads b Q d (f i) (v i)) (hw : ∀ i, Reads c R d (g i) (w i)) :
    Majorizes v w (fun i => markAt b (q i)) := by
  intro a ha
  have hb : ∑ i,a i*(markAt c (q i):ℝ) = 0 := by
    by_cases hc : c = .D
    · simp [hc,markAt]
    simpa only [markAt,hc,mt H.dir hc,ite_false] using ha
  unfold Reads at hv hw
  have hx := (Variation.Represents.combination hv a
    (fun s t r c => ⟨Energy.comb s t r c,comb_vec _ _ _ _ _⟩)).lub
  have hy := (Variation.Represents.combination hw a
    (fun s t r c => ⟨Energy.comb s t r c,comb_vec _ _ _ _ _⟩)).lub
  refine hy.2 ?_
  rintro _ ⟨u,rfl⟩
  have hu := hx.1 (mem_range_self (⟨u.1,H.sub u.1 u.2⟩ : Trial b Q))
  simp only [Variation.score,vec] at hu ⊢
  rw [drop_center (fun i => (h i).left) a ha] at hu
  rw [drop_center (fun i => (h i).right) a hb]
  have hz : (∑ i, a i*(f i).linear Q u.1.1) = ∑ i,a i*(g i).linear R u.1.1 :=
    sum_congr rfl fun i _ => congrArg (a i * ·) ((h i).agree _ u.2)
  rw [hz] at hu
  exact (sub_le_sub_left (H.norm hd u.1 u.2) _).trans hu

theorem finite_product (hg : GaussianBox b Q d μ X) (hh : GaussianBox c R d ν Y)
    (hd : 0 < d) (H : Cuts b Q c R)
    {f g : ι → Frame} {q : ι → ℤ} (h : ∀ i, Fits b Q c R (f i) (g i) (q i))
    (a r : ι → ℝ) (ha : ∀ i, |a i| ≤ r i) :
    0 ≤ ∫ z,func a r (fun x i => (f i).apply (X x)) (fun y i => (g i).apply (Y y)) z
      ∂(μ.prod ν) := by
  have := hg.1
  have := hh.1
  obtain ⟨_,hv,hf⟩ := frame_law hg hd f q (fun i => (h i).left)
  obtain ⟨_,hw,hg⟩ := frame_law hh hd g q (fun i => (h i).right)
  refine cosine_order hf hg (compare H hd h hv hw) ?_ a r ha
  by_cases hc : c = .D
  · right; funext i; simp [markAt,hc]
  left; funext i; simp [markAt,hc,mt H.dir hc]

end Debye.Angular
