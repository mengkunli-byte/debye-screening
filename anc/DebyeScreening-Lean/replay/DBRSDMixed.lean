import DBRSDMixedBase
import DBRatioHalf

open MeasureTheory
noncomputable section
namespace Debye
open RSD
open scoped Classical

set_option maxHeartbeats 700000 in
/-- Independent continuous changes of variables in each integer slab,
followed by the common parity decomposition. Both the transformed
integrability and the equality are required in the replica argument. -/
theorem halfMixed (κ ι : Type) [Fintype κ] [Fintype ι] :
    ∃ J : ℝ, 0 < J ∧
      ∀ F : (((κ → ℤ) × (ι → ℝ)) × ((κ → ℤ) × (ι → ℝ))) → ℝ,
        Integrable F ((mix κ ι).prod (mix κ ι)) →
        (∀ c, Integrable (F ∘ splitPair κ ι c) ((mix κ ι).prod (mix κ ι))) ∧
        (∫ z, F z ∂((mix κ ι).prod (mix κ ι))) =
          J * ∑ c, ∫ z, F (splitPair κ ι c z) ∂((mix κ ι).prod (mix κ ι)) := by
  classical
  obtain ⟨J,hJ,hR⟩ := halfReal ι
  refine ⟨J,hJ,?_⟩
  intro F hF
  have h := (intSlabs F).mp hF
  let e := parityEquiv κ
  let G (c : κ → ZMod 2) := F ∘ splitPair κ ι c
  have hg (c : κ → ZMod 2) : Integrable (G c) (tensor κ ι) := by
    rw [intSlabs]
    constructor
    · intro k
      exact (hR _ (h.1 (e (c,k)))).1
    · have hsum := (e.summable_iff.mpr h.2).prod_factor c
      have he (k : Lat κ) :
          (∫ y, ‖F (slab (e (c,k)) y)‖) = J * ∫ y, ‖G c (slab k y)‖ :=
        (hR _ (h.1 (e (c,k))).norm).2
      refine (hsum.mul_left J⁻¹).congr ?_
      intro k
      change J⁻¹ * (∫ y, ‖F (slab (e (c,k)) y)‖) = _
      rw [he, inv_mul_cancel_left₀ hJ.ne']
  refine ⟨hg,?_⟩
  have hsum := e.summable_iff.mpr (sumSlabs hF).summable
  rw [← (sumSlabs hF).tsum_eq, ← e.tsum_eq]
  change (∑' p, (total F ∘ e) p) = _
  rw [hsum.tsum_prod, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro c _
  change (∑' k, total F (e (c,k))) = J * ∫ z, G c z ∂tensor κ ι
  rw [← (sumSlabs (hg c)).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  exact (hR _ (h.1 (e (c,k)))).2

end Debye
#print axioms Debye.halfMixed
