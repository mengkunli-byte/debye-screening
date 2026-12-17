import DBRatioReplica
import DBRSDMixed

open MeasureTheory
open scoped Classical
namespace Debye

theorem replica_mix (κ ι : Type) [Fintype κ] [Fintype ι] : Replica (mix κ ι) := by
  intro F hm hi h
  obtain ⟨J, hJ, hF⟩ := halfMixed κ ι
  obtain ⟨hI, he⟩ := hF F hi
  rw [he]
  refine mul_nonneg hJ.le (Finset.sum_nonneg (fun c _ => ?_))
  let t : (κ → ℤ) × (ι → ℝ) := (fun i => (c i).val, 0)
  have k : KernelPSD (fun u v => F (splitPair κ ι c (u,v))) := by
    convert h t using 1
    funext u v
    obtain ⟨a,x⟩ := u
    obtain ⟨b,y⟩ := v
    simp only [splitPair, t, Prod.mk_add_mk, Prod.mk_sub_mk, zero_add]
  have me : Measurable (splitPair κ ι c) := by
    unfold splitPair
    fun_prop
  exact k.integral (mix κ ι) (hm.comp me) (hI c)

end Debye
