import DBPinCompare

/-!
# Wrapped traces on a finite family of separated patches

The observed trace is supported on S. I is the set of real integration
variables; the integer integration consists of one winding per patch.
-/
open MeasureTheory Finset
noncomputable section
namespace Debye.Pins
open RealBox

structure Winding (ι κ : Type) [DecidableEq ι] (S : Finset ι) where
  point : κ → ι
  point_in : ∀ i, point i ∈ S
  step : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)
  supp : ∀ c i, i ∉ S → step c i = 0
  eval : ∀ c i, step c (point i) = (2*Real.pi) * c i

namespace Winding
variable {ι κ : Type} [DecidableEq ι] {I J S : Finset ι} (W : Winding ι κ S)

def offset (k : κ → ℤ) := W.step fun i => (k i : ℝ)

def view (k : κ → ℤ) (x : S) := W.offset k x

lemma put_view (k : κ → ℤ) : put S (W.view k) = W.offset k := by
  ext i
  by_cases hi : i ∈ S
  · exact put_mem _ hi
  rw [put_not _ hi]
  exact (W.supp _ _ hi).symm

lemma read (k : κ → ℤ) (i : κ) : W.offset k (W.point i) = 2*Real.pi*(k i : ℝ) :=
  W.eval _ _

@[simp] lemma offset_zero : W.offset 0 = 0 := by
  unfold offset
  rw [show (fun i : κ => (((0 : κ → ℤ) i) : ℝ)) = 0 by ext; simp,map_zero]

def shape (I : Finset ι) : LatentSpan κ I →ₗ[ℝ] (ι → ℝ) :=
  W.step.comp (LinearMap.fst ℝ _ _) + (put I).comp (LinearMap.snd ℝ _ _)

lemma shape_inj (hd : Disjoint I S) : Function.Injective (W.shape I) := by
  rintro ⟨c,u⟩ ⟨d,v⟩ h
  change W.step c + put I u = W.step d + put I v at h
  have hc : c = d := by
    ext i
    have hx := congrFun h (W.point i)
    have hn : W.point i ∉ I := disjoint_left.mp hd.symm (W.point_in _)
    simp only [Pi.add_apply,W.eval,put_not _ hn,add_zero] at hx
    exact mul_left_cancel₀ (by positivity : (2:ℝ)*Real.pi ≠ 0) hx
  subst d
  exact Prod.ext rfl (put_inj I (add_left_cancel h))

variable [Fintype ι] [Fintype κ] {A B : RealBox ι}

def mass (B : RealBox ι) (I : Finset ι) (y : ι → ℝ) :=
  ∫ z : Latent κ I,B.weight (y+(W.offset z.1 + put I z.2)) ∂mix κ I

lemma aligned_mass (ha : ∀ i,0 ≤ B.activity i) (I : Finset ι) (y : ι → ℝ) :
    (B.aligned ha).mass (Aligned.along (W.shape I)) y 0 (mix κ I) = W.mass B I y := by
  change (∫ z : Latent κ I,(B.aligned ha).weight 0 (y+(W.offset z.1 + put I z.2))
    ∂mix κ I) = _
  rw [B.aligned_weight ha]
  rfl

lemma dom (h : Restore A B) (hd : Disjoint I S) (y : ι → ℝ) :
    W.mass B I y * W.mass A I 0 ≤ W.mass A I y * W.mass B I 0 := by
  simpa only [W.aligned_mass] using h.raises.dom (A.proper h.bot h.pos (W.shape_inj hd)) y 0

lemma weight_int (h : B.Grounded) (ha : ∀ i,0 ≤ B.activity i)
    (hd : Disjoint I S) (y : ι → ℝ) :
    Integrable (fun z : Latent κ I => B.weight (y+(W.offset z.1 + put I z.2))) (mix κ I) := by
  have H := (B.proper h ha (W.shape_inj hd)).fiber_int y 0
  change Integrable (fun z : Latent κ I => (B.aligned ha).weight 0
    (y+(W.offset z.1 + put I z.2))) (mix κ I) at H
  rwa [B.aligned_weight ha] at H

lemma series (h : B.Grounded) (ha : ∀ i,0 ≤ B.activity i)
    (hd : Disjoint I S) (y : ι → ℝ) :
    HasSum (fun k => fibre B I (y+W.offset k)) (W.mass B I y) := by
  have hm : mix κ I = Measure.sum (fun k : κ → ℤ =>
      Measure.map (Prod.mk k) (volume : Measure (I → ℝ))) := by
    unfold mix Measure.count
    simp only [Measure.prod_sum_left, Measure.dirac_prod]
  have hi := W.weight_int h ha hd y
  unfold mass
  rw [hm] at hi ⊢
  have H := hasSum_integral_measure hi
  simp_rw [(measurableEmbedding_prodMk_left _).integral_map] at H
  simpa only [Function.comp_apply,fibre,add_assoc] using H

lemma pos (h : B.Grounded) (ha : ∀ i,0 ≤ B.activity i)
    (hd : Disjoint I S) (y : ι → ℝ) : 0 < W.mass B I y := by
  have hp k := (admits_all h I).pos ha (y+W.offset k)
  have ht := W.series h ha hd y
  rw [← ht.tsum_eq]
  exact (hp 0).trans_le (ht.summable.le_tsum 0 (fun _ _ => (hp _).le))

end Winding
end Debye.Pins
