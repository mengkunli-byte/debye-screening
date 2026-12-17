import DBWindProd
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Pins
open RealBox
variable {ι ν κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ν] [Fintype ν] [Fintype κ]
  {A B : RealBox ι} {X : RealBox ν} {F : (ι → ℝ) → ℝ} {T V O U : Finset ν}

namespace Reindex
variable (e : ν ↪ ι)

def send (x : ν → ℝ) := Function.extend e x 0

omit [DecidableEq ι] [Fintype ι] [Fintype ν] [DecidableEq ν] in
@[simp] lemma send_at (x : ν → ℝ) (i : ν) : send e x (e i) = x i :=
  e.injective.extend_apply _ _ i

omit [DecidableEq ι] [Fintype ι] [Fintype ν] [DecidableEq ν] in
lemma send_zero (x : ν → ℝ) (i : ι) (h : ¬∃ j,e j=i) : send e x i = 0 :=
  Function.extend_apply' _ _ _ h

omit [Fintype ι] [Fintype ν] in
lemma put_rename (I : Finset ν) (u : I → ℝ) :
    put (I.map e) (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (equivMap e I) u) =
      send e (put I u) := by
  funext i
  by_cases hi : i ∈ I.map e
  · obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    rw [put_mem _ hi,send_at,put_mem _ hj]
    exact MeasurableEquiv.piCongrLeft_apply_apply (equivMap e I) (β:=fun _ => ℝ) u ⟨j,hj⟩
  rw [put_not _ hi]
  by_cases he : ∃ j,e j=i
  · obtain ⟨j,rfl⟩ := he
    rw [send_at,put_not _ (fun hj => hi (mem_map_of_mem _ hj))]
  exact (send_zero e _ _ he).symm

omit [Fintype ι] [Fintype ν] in
lemma integral (I : Finset ν) (G : (ι → ℝ) → ℝ) :
    (∫ x,G (put (I.map e) x)) = ∫ u,G (send e (put I u)) := by
  have hm := volume_measurePreserving_piCongrLeft (fun _ : I.map e => ℝ) (equivMap e I)
  have he := (hm.integral_comp' (fun v => G (put (I.map e) v))).symm
  simpa only [Function.comp_apply,put_rename] using he

omit [Fintype ν] in
lemma fibre_eq (I : Finset ν) (B : RealBox ι) :
    fibre B (I.map e) 0 = ∫ u,B.weight (send e (put I u)) := by
  simp only [fibre,zero_add]
  exact integral e I _

lemma rat_eq {c : ℝ} (hc : c ≠ 0)
    (hs : ∀ x, (∀ i∉V,x i = 0) → B.weight (send e x) = c * X.weight x) :
    rat B (V.map e) (T.map e) = rat X V T := by
  have hi {I : Finset ν} (hut : I ⊆ V) : fibre B (I.map e) 0 = c * fibre X I 0 := by
    rw [fibre_eq,fibre,←integral_const_mul]
    simp only [zero_add]
    apply integral_congr_ae
    exact ae_of_all _ fun _ => hs _ (fun i hn => put_not _ (fun h => hn (hut h)))
  rw [rat,←map_sdiff,hi sdiff_subset,hi (Subset.refl _),mul_div_mul_left _ _ hc,rat]

end Reindex
end Debye.Pins
