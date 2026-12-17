import DBRSDParity
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Prod

open MeasureTheory
noncomputable section
namespace Debye

abbrev mix (κ ι : Type) [Fintype κ] [Fintype ι] : Measure ((κ → ℤ) × (ι → ℝ)) :=
  Measure.count.prod volume

def splitPair (κ ι : Type) (c : κ → ZMod 2)
    (z : ((κ → ℤ) × (ι → ℝ)) × ((κ → ℤ) × (ι → ℝ))) :=
  (((fun i => (c i).val : κ → ℤ) + z.1.1 + z.2.1, z.1.2 + z.2.2),
   (z.1.1 - z.2.1, z.1.2 - z.2.2))

namespace RSD

variable {κ ι : Type} [Fintype κ] [Fintype ι]
abbrev Lat (κ : Type) := (κ → ℤ) × (κ → ℤ)
abbrev Cont (ι : Type) := (ι → ℝ) × (ι → ℝ)
abbrev Domain (κ ι : Type) := ((κ → ℤ) × (ι → ℝ)) × ((κ → ℤ) × (ι → ℝ))
abbrev tensor (κ ι : Type) [Fintype κ] [Fintype ι] := (mix κ ι).prod (mix κ ι)

def slab (k : Lat κ) : Cont ι → Domain κ ι := Prod.map (Prod.mk k.1) (Prod.mk k.2)

omit [Fintype ι] in
lemma slab_emb (k : Lat κ) : MeasurableEmbedding (slab (ι := ι) k) :=
  (measurableEmbedding_prodMk_left k.1).prodMap (measurableEmbedding_prodMk_left k.2)

lemma slabs : tensor κ ι =
    Measure.sum (fun k : Lat κ => Measure.map (slab (ι := ι) k) volume) := by
  have h : mix κ ι =
      Measure.sum (fun n : κ → ℤ => Measure.map (Prod.mk n) (volume : Measure (ι → ℝ))) := by
    unfold mix Measure.count
    simp only [Measure.prod_sum_left, Measure.dirac_prod]
  unfold tensor
  rw [h, Measure.prod_sum]
  congr 1
  funext k
  exact Measure.map_prod_map _ _ measurable_prodMk_left measurable_prodMk_left

lemma intSlabs (F : Domain κ ι → ℝ) :
    Integrable F (tensor κ ι) ↔
      (∀ k : Lat κ, Integrable (fun y => F (slab k y))) ∧
        Summable (fun k : Lat κ => ∫ y, ‖F (slab k y)‖) := by
  rw [slabs, integrable_sum_measure_iff]
  simp_rw [(slab_emb _).integrable_map_iff, (slab_emb _).integral_map]
  rfl

def total (F : Domain κ ι → ℝ) (k : Lat κ) : ℝ := ∫ y, F (slab k y)

lemma sumSlabs {F : Domain κ ι → ℝ} (h : Integrable F (tensor κ ι)) :
    HasSum (total F) (∫ z, F z ∂tensor κ ι) := by
  rw [slabs] at h ⊢
  have h' := hasSum_integral_measure h
  simp_rw [(slab_emb _).integral_map] at h'
  exact h'

end RSD
end Debye
