import DBRiemann
import DBLaplacian
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Exact mesh energies of smooth forward differences. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye.Grid

def fd (f : Test) (v : Plane) (h : ℝ) (x : Plane) := (f.1 (x + h • v) - f.1 x) / h

lemma fd_rep (f : Test) (v : Plane) {h : ℝ} (hh : 0 < h) (x : Plane) :
    ∃ t ∈ Set.Ioo 0 h, fd f v h x = (f.dir v).1 (x + t • v) := by
  have hc : Continuous (fun t : ℝ => f.1 (x + t • v)) :=
    f.2.1.continuous.comp (by fun_prop)
  have hD (t : ℝ) :
      HasDerivAt (fun t : ℝ => f.1 (x+t • v)) ((f.dir v).1 (x+t • v)) t := by
    have hs : HasDerivAt (fun t : ℝ => x+t • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    exact (f.diff _).hasFDerivAt.comp_hasDerivAt _ hs
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ _ hh hc.continuousOn (fun r _ => hD r)
  exact ⟨t,ht,by simpa [fd] using he.symm⟩

lemma fd_sum (q : Square) (f : Test) (v : Plane) :
    Tendsto (fun N => mesh N ^ 2 * ∑ i : Site (order q N),
      (fd f v (mesh N) (location q.center (mesh N) i))^2)
      atTop (𝓝 (∫ x in q.inside, ((f.dir v).1 x)^2)) := by
  let g := f.dir v
  obtain ⟨C,hC⟩ := (g.2.2.image g.2.1.continuous).isBounded.exists_norm_le
  refine changing_sum q _ _ (C:=C^2) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN i
    have hn : 0 < mesh N := by unfold mesh; positivity
    obtain ⟨t,_,he⟩ := fd_rep f v hn (location q.center (mesh N) i)
    rw [he,norm_pow]
    change ‖g.1 _‖^2 ≤ _
    by_cases h : location q.center (mesh N) i+t • v ∈ tsupport g.1
    · exact pow_le_pow_left₀ (norm_nonneg _) (hC _ ⟨_,h,rfl⟩) _
    rw [image_eq_zero_of_notMem_tsupport h,norm_zero]
    simpa using sq_nonneg C
  intro x _ i hi
  have ht (N : ℕ) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ mesh N ∧
      (0 < N → fd f v (mesh N) (location q.center (mesh N) (i N)) =
        g.1 (location q.center (mesh N) (i N) + t • v)) := by
    by_cases hN : 0 < N
    · obtain ⟨t,ht,he⟩ := fd_rep f v (show 0 < mesh N by unfold mesh; positivity)
        (location q.center (mesh N) (i N))
      exact ⟨t, ht.1.le, ht.2.le, fun _ => he⟩
    · exact ⟨0,le_rfl,by unfold mesh; positivity,fun h => (hN h).elim⟩
  choose t ht₁ ht₂ he using ht
  have h₀ : Tendsto t atTop (𝓝 0) := squeeze_zero ht₁ ht₂ mesh_zero
  have hk : Tendsto (fun N => location q.center (mesh N) (i N) + t N • v) atTop (𝓝 x) := by
    simpa using hi.add (h₀.smul (tendsto_const_nhds (x:=v)))
  apply (((g.2.1.continuous.tendsto x).comp hk).pow 2).congr'
  exact (eventually_gt_atTop 0).mono fun N hN => congrArg (·^2) (he N hN).symm

end Debye.Grid
