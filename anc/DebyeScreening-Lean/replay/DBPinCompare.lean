import DBPinCollar

/-!
# Product comparison at positive mass

This is a statement about actual laws with their actual zero-trace
partition integrals. No conditional independence hypothesis is required.
-/
open Finset MeasureTheory
noncomputable section
namespace Debye.Pins

variable {ι κ : Type} [DecidableEq ι] [Fintype ι] {B : RealBox ι}
    {U : Finset κ} {T D V H O W : κ → Finset ι}

theorem tile_product (hb : Warm B)
    (hp : ∀ i ∈ U,∀ j ∈ U,i ≠ j → Disjoint (D i) (D j))
    (F : κ → (ι → ℝ) → ℝ) (hf : ∀ i ∈ U,TestOn (F i) (D i)) :
    (∫ x,∏ i ∈ U,F i x ∂(tiles B U D).law) =
      ∏ i ∈ U,∫ x,F i x ∂(within B (D i)).law := by
  have hg := hb.tiles U D
  rw [←probe_all,(islands_tiles B hp).probe_prod hf (admits_all hg.ground _) hb.pos]
  apply prod_congr rfl
  intro i hi
  rw [←probe_all,(same_tile B hp i hi).probe_eq]
  exact ((isolates_within B _).probe_eq (admits_all (hb.within _).ground _) hb.pos (hf i hi)).symm

theorem collar_compare (hb : Warm B)
    (h : ∀ i ∈ U,Collar B (T i) (D i) (V i) (H i) (O i) (W i))
    (hp : ∀ i ∈ U,∀ j ∈ U,i ≠ j → Disjoint (D i) (D j))
    {C : κ → ℝ} (hc : ∀ i ∈ U,hb.rate (D i) (H i) (O i) ≤ C i)
    (F : κ → (ι → ℝ) → ℝ) (hf : ∀ i ∈ U,TestOn (F i) (T i)) :
    (∫ x,∏ i ∈ U,F i x ∂B.law) ≤
      ∏ i ∈ U,Real.exp (C i)*(∫ x,F i x ∂(within B (D i)).law) := by
  rw [prod_mul_distrib,← tile_product hb hp F
    (fun i hi => (hf i hi).mono (h i hi).sub)]
  exact (hb.restore U D).transfer (test_prod hf) (collar_cost hb h hp hc)

end Debye.Pins
