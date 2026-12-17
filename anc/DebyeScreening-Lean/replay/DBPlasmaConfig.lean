import DBPlasmaKernel
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The continuum configuration space has null diagonals. The exact
pointwise formula stabilizes before the common circle cutoff is removed. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye.Plasma
open Grid Radial Contour

variable {k : ℕ} {Q : Square} {ε d : ℝ}

def dom (Q : Square) (ε : ℝ) (k : ℕ) :=
  Set.univ.pi (fun _ : Fin k => Q.core ε)

lemma dom_meas (Q : Square) (ε : ℝ) (k : ℕ) : MeasurableSet (dom Q ε k) :=
  MeasurableSet.univ_pi fun _ => core_meas Q ε

lemma restrict_dom (Q : Square) (ε : ℝ) (k : ℕ) :
    volume.restrict (dom Q ε k) = cores Q ε k := by
  unfold dom cores
  rw [volume_pi,Measure.restrict_pi_pi]

lemma restrict_cores (Q : Square) (he : 0 ≤ ε) (k : ℕ) :
    (cores Q 0 k).restrict (dom Q ε k) = cores Q ε k := by
  rw [← restrict_dom,← restrict_dom]
  refine Measure.restrict_restrict_of_subset ?_
  exact fun _ h i hi => (add_le_add_right he _).trans_lt (h i hi)

lemma ae_distinct (Q : Square) (k : ℕ) :
    ∀ᵐ y ∂cores Q 0 k, Function.Injective y := by
  rw [← restrict_dom]
  apply ae_restrict_of_ae
  have h (i j : Fin k) : ∀ᵐ y : Fin k → Plane, i ≠ j → y i ≠ y j := by
    by_cases hh : i=j
    · simp [hh]
    let L : (Fin k → Plane) →ₗ[ℝ] Plane := LinearMap.proj (R:=ℝ) (φ:=fun _ => Plane) i - LinearMap.proj (R:=ℝ) (φ:=fun _ => Plane) j
    have hL : L.ker ≠ ⊤ := by
      rw [ne_eq,LinearMap.ker_eq_top]
      intro e
      have he : L (fun a => if a=i then (1:Plane) else 0) = 0 := by rw [e]; rfl
      simp [L,Ne.symm hh] at he
    apply ae_iff.mpr
    refine measure_mono_null ?_ (Measure.addHaar_submodule volume L.ker hL)
    intro y hy
    simp only [Set.mem_ofPred_eq,not_forall,not_not] at hy
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr hy.choose_spec)
  have ht : ∀ᵐ y : Fin k → Plane, ∀ i j, i ≠ j → y i ≠ y j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)
  exact ht.mono fun y hy _ _ hxy => by_contra fun h => hy _ _ h hxy

def eps (Q : Square) (n : ℕ) := Q.radius / rad n

lemma eps_pos (Q : Square) (n : ℕ) : 0 < eps Q n := div_pos Q.pos (rad_pos n)

lemma eps_le (Q : Square) (n : ℕ) : eps Q n ≤ Q.radius :=
  div_le_self Q.pos.le (by unfold rad; simp)

lemma eps_zero (Q : Square) : Tendsto (eps Q) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop rad_top

lemma eps_small (Q : Square) : Tendsto (eps Q) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨eps_zero Q, Eventually.of_forall (eps_pos Q)⟩

lemma eventual_good (Q : Square) (k : ℕ) :
    ∀ᵐ y ∂cores Q 0 k, ∀ᶠ n in atTop, y ∈ dom Q (eps Q n) k ∧
      ∀ i j, i ≠ j → 2*eps Q n ≤ sep (y i) (y j) := by
  filter_upwards [ae_distinct Q k, ae_cores Q 0 k] with y hy hc
  refine Eventually.and ?_ ?_
  · have ht : ∀ᶠ n in atTop, ∀ i, y i ∈ Q.core (eps Q n) :=
      eventually_all.mpr fun i =>
       (tendsto_const_nhds.add (eps_zero Q)).eventually
         (gt_mem_nhds (show ‖y i-Q.center‖+0 < Q.radius from hc i))
    exact ht.mono fun _ hh i _ => hh i
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i=j
  · exact Eventually.of_forall fun _ hn => (hn hij).elim
  have hp : 0 < sep (y i) (y j) :=
    (dist_pos.mpr (hy.ne hij)).trans_le (sep_ge _ _)
  have ht := (eps_zero Q).const_mul (2:ℝ)
  rw [mul_zero] at ht
  exact (ht.eventually (gt_mem_nhds hp)).mono fun _ h _ => h.le

end Debye.Plasma
