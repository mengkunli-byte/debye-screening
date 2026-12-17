import DBPlasmaMoment
import DBPlasma

/-! Identification of the plasma at a given realized finite-volume P law.
The only remaining premise at this stage is the finite-volume law itself.
No explicit formula for the covariance kernel or the bare moments is assumed. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye.Plasma
open Grid Contour
variable {k : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {Q : Square} {d : ℝ} {X : Ω → Probe → ℝ} {V : Ω → Weight → ℂ}

abbrev indexer (k : ℕ) : Marks k ≃ Fin (Fintype.card (Marks k)) := Fintype.equivFin _
def signs (k : ℕ) (i : Fin (Fintype.card (Marks k))) := ((indexer k).symm i).2

lemma zero_signs (k : ℕ) : (∑ i, charge (signs k i)) = 0 := by
  rw [← (indexer k).sum_comp]
  simp [signs,Fintype.sum_prod_type,charge]

def reindex (k : ℕ) := MeasurableEquiv.piCongrLeft (fun _ => Plane) (indexer k)

lemma index_measure (Q : Square) (k : ℕ) : MeasurePreserving (⇑(reindex k))
    (volume.restrict (config Q k)) (cores Q 0 (Fintype.card (Marks k))) := by
  have := Q.core_finite 0
  have he : config Q k = Set.univ.pi (fun _ : Marks k => Q.core 0) := by
    ext y
    simp [config,Set.mem_pi,Square.core,Square.inside]
  rw [he,volume_pi,Measure.restrict_pi_pi]
  exact measurePreserving_piCongrLeft (α:=fun _ => Plane)
    (fun _ => volume.restrict (Q.core 0)) (indexer k)

lemma reindex_apply (y : Positions k) (i : Marks k) : reindex k y (indexer k i) = y i :=
  MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => Plane) (indexer k) y i

lemma gas_index (y : Positions k) : gas d (signs k) (reindex k y) = density d k y := by
  unfold gas density
  rw [← (indexer k).prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  rw [← (indexer k).prod_comp]
  simp only [signs,reindex_apply,Equiv.apply_eq_iff_eq,Equiv.symm_apply_apply]

lemma mark_index (W : Marks k → Weight) (y : Positions k) :
    markedWeight (signs k) (W ∘ (indexer k).symm) (reindex k y) =
    ∏ i, signed (W i (y i)) i.2 := by
  unfold markedWeight
  rw [← (indexer k).prod_comp]
  simp only [signs,reindex_apply,Equiv.symm_apply_apply,Function.comp_apply]

lemma vertex_index (W : Marks k → Weight) (a : Sample) :
    vertexProd (signs k) (W ∘ (indexer k).symm) a = ∏ i, signed (a.2 (W i)) i.2 := by
  unfold vertexProd
  rw [← (indexer k).prod_comp]
  simp only [signs,Equiv.symm_apply_apply,Function.comp_apply]

theorem bare (hg : GaussianBox .P Q d μ X) (hv : VertexLimit Q d μ X V)
    (hd : 0 < d) (hd1 : d < 1) : Bare d Q (μ.map (rawSample X V)) := by
  constructor
  · intro k
    have h := (index_measure Q k).integrable_comp_of_integrable
      (gas_int hg hd hd1 (signs k) (zero_signs k))
    simpa only [IntegrableOn,Function.comp_def,gas_index] using h
  · intro k W
    have h := moments_neutral hg hv hd hd1 (signs k) (W ∘ (indexer k).symm) (zero_signs k)
    rw [← (index_measure Q k).integral_comp'] at h
    simpa only [vertex_index,mark_index,gas_index] using h
  · intro n m hnm w v
    let s := Fin.append (fun _ : Fin n => true) (fun _ : Fin m => false)
    have hs : (∑ i, charge (s i)) ≠ 0 := by
      rw [Fin.sum_univ_add]
      simp [s,charge]
      rw [← sub_eq_add_neg,sub_eq_zero]
      exact_mod_cast hnm
    simpa only [s,vertexProd,Fin.prod_univ_add,Fin.append_left,Fin.append_right,signed,
      ite_true,Bool.false_eq_true,ite_false] using moments_off hg hv hd hd1 s (Fin.append w v) hs

end Debye.Plasma
namespace Debye
theorem planeMoments {d : ℝ} (hd : 0 < d) (hd1 : d < 1) : PlaneMoments d := by
  intro q Ω m ρ X V hX hV
  exact ⟨hX.raw_exp hV hd hd1,Plasma.bare hX hV hd hd1⟩

theorem identify_plane {d z : ℝ} {ν : Family} {Z : Partitions}
    (hd : 0 < d) (hd1 : d < 1) (hz : 0 < z) (hf : finiteFamily d z ν Z) :
    identification d z ν Z :=
  identification_of hz hf (planeMoments hd hd1)

end Debye

#print axioms Debye.planeMoments
#print axioms Debye.identify_plane
