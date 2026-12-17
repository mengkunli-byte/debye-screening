import DBMirrorBox

/-! Positivity follows by conditioning on the mid-line; the two future
functionals then contribute conjugate integrals. This proof uses the actual
Lebesgue densities and does not postulate an RP disintegration. -/
open MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
namespace Debye

lemma mirror_integral {C H : Type} [MeasurableSpace C] [MeasurableSpace H]
    (μ : Measure C) (ν : Measure H) [SFinite μ] [SFinite ν]
    (f : C × H × H → ℂ) (hf : Integrable f (μ.prod (ν.prod ν)))
    (r : C → ℝ) (hr : ∀ c, 0 ≤ r c) (p : C → H → ℂ)
    (h : ∀ c y z, f (c,y,z) = ((r c : ℂ) * p c y) * conj (p c z)) :
    let b := ∫ x, f x ∂μ.prod (ν.prod ν)
    0 ≤ b.re ∧ b.im = 0 := by
  have hsum :
      (∫ x, f x ∂μ.prod (ν.prod ν)) =
      ((∫ c, r c * Complex.normSq (∫ y, p c y ∂ν) ∂μ : ℝ) : ℂ) := by
    rw [integral_prod f hf, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hf.prod_right_ae] with c hc
    rw [integral_prod _ hc]
    simp only [h,integral_const_mul,integral_mul_const,integral_conj,
      mul_assoc,Complex.mul_conj, Complex.ofReal_mul]
  dsimp only
  rw [hsum]
  exact ⟨integral_nonneg fun c => mul_nonneg (hr c) (Complex.normSq_nonneg _),rfl⟩

namespace RealBox
variable {ι : Type} [Fintype ι] (B : RealBox ι)

lemma ceval (F : (ι → ℝ) → ℂ) :
    (∫ x, F x ∂B.law) = ∫ x, ((B.weight x / B.Z : ℝ) : ℂ) * F x := by
  let f := fun x => B.weight x / B.Z
  have hn : ∀ x, 0 ≤ f x := fun x =>
    div_nonneg (B.weight_nonneg x) (integral_nonneg B.weight_nonneg)
  have hm : AEMeasurable f volume := B.weight_cont.aemeasurable.div_const B.Z
  change (∫ x, F x ∂densityLaw volume f) = ∫ x, ((f x : ℝ) : ℂ) * F x
  rw [densityLaw, integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (hn _), Complex.real_smul]

end RealBox

namespace Grid
variable {m n : ℕ}

lemma location_rev (a : ℝ) (i : Site n) :
    location 0 a (rev i) = ((location 0 a i).1,-(location 0 a i).2) := by
  refine Prod.ext rfl ?_
  simp only [location,rev_ht,Prod.snd_zero,Nat.cast_sub (show i.2.val + 1 ≤ n by omega),
    Nat.cast_add, Nat.cast_one]
  ring

lemma screen_rev (a : ℝ) (x : Heights n) :
    OS.reflect (screen 0 a x) = screen 0 a (x ∘ rev) := by
  funext f
  simp only [OS.reflect,screen,OS.flipTest,Function.comp_apply]
  congr 1
  refine Eq.trans ?_ (Equiv.sum_comp (symm n) (fun i => x (rev i) * f.1 (location 0 a i)))
  apply Finset.sum_congr rfl
  intro i _
  simp only [symm,Equiv.coe_fn_mk,rev_rev,location_rev]

lemma screen_future (a : ℝ) (ha : 0 ≤ a) {f : Test} (hf : OS.InFuture f)
    (x : Seam m) (y z w : Half m) :
    screen 0 a (pack m (x,y,z)) f = screen 0 a (pack m (x,y,w)) f := by
  obtain ⟨δ,hδ,hu⟩ := hf
  unfold screen
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rcases le_total m i.2.val with hi|hi
  · rw [pack_hi hi x y z w]
  · have hs : (location 0 a i).2 ≤ 0 := by
      have hl : (i.2.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi
      simp only [location,Prod.snd_zero,zero_add,Nat.cast_add,Nat.cast_mul,
        Nat.cast_ofNat,Nat.cast_one]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ha
    rw [hu _ (hs.trans hδ.le),mul_zero,mul_zero]

lemma cylinder_future (a : ℝ) (ha : 0 ≤ a) {F : OS.Functional} (hF : OS.Cylinder F)
    (x : Seam m) (y z : Half m) :
    F (screen 0 a (pack m (x,y,z))) = F (screen 0 a (pack m (x,y,0))) := by
  obtain ⟨I,hI,p,g,hp,_,_,e⟩ := hF
  rw [e,e]
  exact congrArg g (funext fun i => screen_future a ha (hp i) x y z 0)

/-- Reflection positivity of the genuine discrete Gibbs law, for every
positive or zero activity (in fact any real activity), on every odd square
with a grounded wall or positive mass. -/
theorem mesh_RP (m : ℕ) (d A t a : ℝ) (b : Wall) (hd : 0 < d) (ht : 0 ≤ t)
    (hb : b = .D ∨ 0 < t) (ha : 0 ≤ a) (F : OS.Functional) (hF : OS.Cylinder F) :
    let v := ∫ x, conj (F (OS.reflect (screen 0 a x))) *
        F (screen 0 a x) ∂(box (2*m+1) d A t b).law
    0 ≤ v.re ∧ v.im = 0 := by
  let B := box (2*m+1) d A t b
  have hg : B.Grounded := grounded _ _ _ _ _ hd ht hb
  let s := screen (n:=2*m+1) 0 a
  let g := fun x => conj (F (OS.reflect (s x))) * F (s x)
  have hm : Measurable g :=
    (Complex.continuous_conj.measurable.comp (hF.measurable.comp (OS.measurable_reflect.comp (measurable_screen 0 a)))).mul
      (hF.measurable.comp (measurable_screen 0 a))
  let f := fun x => ((B.weight x / B.Z : ℝ) : ℂ) * g x
  have hf : Integrable f volume := by
    obtain ⟨C,hC⟩ := hF.bdd
    refine ((B.weight_int hg).div_const B.Z).ofReal.mul_bdd
      (c:=C*C) hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simp only [g,norm_mul,RCLike.norm_conj]
    exact mul_le_mul (hC _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hC 0))
  let W := fun (x : Seam m) (y : Half m) => B.weight (pack m (x,y,0))
  let r := fun x => (B.Z * W x 0)⁻¹
  let p := fun x y => (W x y : ℂ) * F (s (pack m (x,y,0)))
  have he : ∀ x y z, (f ∘ pack m) (x,y,z) = ((r x : ℂ) * p x y) * conj (p x z) := by
    intro x y z
    have hw : B.weight (pack m (x,y,z)) / B.Z = r x * W x y * W x z := by
      have hZ := (B.Z_pos hg).ne'
      have hw := (B.weight_pos (pack m (x,0,0))).ne'
      dsimp only [r,W]
      field_simp
      nlinarith only [show B.weight (pack m (x,y,z))*B.weight (pack m (x,0,0)) =
        B.weight (pack m (x,y,0))*B.weight (pack m (x,z,0)) from weight_split d A t b x y z]
    simp only [Function.comp_apply,f,g,s,hw,screen_rev,← pack_swap, p,
      Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
    rw [cylinder_future a ha hF x y z,cylinder_future a ha hF x z y]
    ring
  have hn : ∀ x, 0 ≤ r x := fun x =>
    (inv_pos.mpr (mul_pos (B.Z_pos hg) (B.weight_pos _))).le
  have hp := (pack_mp m)
  have hint := (hp.integrable_comp hf.aestronglyMeasurable).mpr hf
  change 0 ≤ (∫ x, g x ∂B.law).re ∧ (∫ x, g x ∂B.law).im = 0
  rw [B.ceval]
  change 0 ≤ (∫ x, f x).re ∧ (∫ x, f x).im = 0
  rw [← hp.integral_comp' f]
  exact mirror_integral volume volume _ hint r hn p he

end Grid
end Debye

#print axioms Debye.Grid.mesh_RP
