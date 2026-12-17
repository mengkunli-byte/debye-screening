import DBRoom

/-! Exact reindexing of the central FK test. All open edges remain
nearest-neighbour bonds with their original one-copy orientation.
The strength of the interactions, not the wall pins, determines the
conditional law on this collar. -/
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace Debye

lemma Bond.eval_map {ι κ : Type*} (f : ι ↪ κ) (s : Finset ι)
    {q : κ → ℝ} {r : ι → ℝ} (he : ∀ i, q (f i) = r i)
    (g : Finset κ → ℝ) :
    eval q (s.map f) g = eval r s (fun I => g (I.map f)) := by
  let j : Finset ι ↪ Finset κ := ⟨Finset.map f, map_injective f⟩
  have hn : s.powerset.map j = (s.map f).powerset := by
    apply eq_of_subset_of_card_le
    · intro I hI
      obtain ⟨J,hj,rfl⟩ := mem_map.mp hI
      exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hj))
    · simp only [card_map,card_powerset,le_refl]
  rw [eval,eval,← hn,sum_map]
  apply sum_congr rfl
  intro I _
  change mass q (s.map f) (I.map f) * g (I.map f) = _
  rw [mass,mass,← map_sdiff,prod_map,prod_map]
  simp only [he]

namespace Cross.Room
open Grid RealBox
variable {d R n : ℕ} {x : Cell} (h : Room d R n) (hx : x ∈ square n)
  {β A T : ℝ}

lemma index_window :
    bondWindow (box d β A 0 .D) (origin R) R x =
      (bondWindow (box (side R) β A 0 .N) (inner R) R (0,0)).map (h.pairIndex hx) := by
  ext e
  constructor
  · intro he
    obtain ⟨hs,h₁,h₂⟩ := mem_filter.mp he
    obtain ⟨a,_,ha⟩ := mem_map.mp (h.index_core hx (mem_filter.mpr ⟨mem_univ _,h₁⟩))
    obtain ⟨b,_,hb⟩ := mem_map.mp (h.index_core hx (mem_filter.mpr ⟨mem_univ _,h₂⟩))
    refine mem_map.mpr ⟨(a,b),mem_filter.mpr ⟨?_,?_,?_⟩,Prod.ext ha hb⟩
    · apply (mem_bonds (a,b)).mpr
      apply (h.index_step hx a b).mp
      rw [ha,hb]
      exact (mem_bonds e).mp hs
    · exact (h.index_collar hx a).mp (ha.symm ▸ h₁)
    · exact (h.index_collar hx b).mp (hb.symm ▸ h₂)
  · intro he
    obtain ⟨j,hj,rfl⟩ := mem_map.mp he
    obtain ⟨hs,h₁,h₂⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨(mem_bonds _).mpr ((h.index_step hx j.1 j.2).mpr
      ((mem_bonds j).mp hs)),(h.index_collar hx _).mpr h₁,(h.index_collar hx _).mpr h₂⟩

lemma index_link (S : Finset (Site (side R) × Site (side R))) (i j : Site (side R)) :
    Link (S.map (h.pairIndex hx)) (h.index hx i) (h.index hx j) ↔ Link S i j := by
  change h.pairIndex hx (i,j) ∈ S.map (h.pairIndex hx) ∨
    h.pairIndex hx (j,i) ∈ S.map (h.pairIndex hx) ↔ _
  simp only [mem_map',Link]

lemma index_long (S : Finset (Site (side R) × Site (side R))) :
    LocalLong (origin R) R x (S.map (h.pairIndex hx)) ↔ LocalLong (inner R) R (0,0) S := by
  constructor
  · rintro ⟨w,l,hw,hd,hc⟩
    have hs (i : ℕ) : ∃ j, i ≤ l → h.index hx j = w i := by
      by_cases hi : i ≤ l
      · obtain ⟨j,_,hj⟩ := mem_map.mp (h.index_core hx
          (mem_filter.mpr ⟨mem_univ _,hc i hi⟩))
        exact ⟨j,fun _ => hj⟩
      · exact ⟨(⟨0,Nat.zero_lt_succ _⟩,⟨0,Nat.zero_lt_succ _⟩),fun h' => (hi h').elim⟩
    choose v hv using hs
    refine ⟨v,l,?_,?_,?_⟩
    · intro i hi
      rw [← h.index_link hx S, hv i hi.le, hv _ hi]
      exact hw i hi
    · rw [← h.index_dist hx, hv 0 (Nat.zero_le _), hv l le_rfl]
      exact hd
    · intro i hi
      rw [← h.index_collar hx, hv i hi]
      exact hc i hi
  · rintro ⟨w,l,hw,hd,hc⟩
    refine ⟨fun i => h.index hx (w i),l,?_,?_,?_⟩
    · exact fun i hi => (h.index_link hx S _ _).mpr (hw i hi)
    · rwa [h.index_dist hx]
    · exact fun i hi => (h.index_collar hx _).mpr (hc i hi)

lemma index_raw (v : Heights (side R)) :
    raw (box d β A 0 .D) (origin R) R x
      (principalLift (univ.map (h.index hx)) T (placed (h.index hx) v)) =
    raw (box (side R) β A 0 .N) (inner R) R (0,0) (principalLift univ T v) := by
  have he (e : Site (side R) × Site (side R)) :
      (box d β A 0 .D).edgeProb
        (principalLift (univ.map (h.index hx)) T (placed (h.index hx) v)) (h.pairIndex hx e) =
      (box (side R) β A 0 .N).edgeProb (principalLift univ T v) e := by
    change (box d β A 0 .D).edgeProb _ (h.index hx e.1,h.index hx e.2) = _
    simp only [edgeProb,shutLog,placed_lift,box]
  rw [raw,raw,h.index_window hx,Bond.eval_map _ _ he]
  simp only [h.index_long hx]

lemma index_integral (μ : Measure (Heights (side R))) :
    (∫ v, raw (box d β A 0 .D) (origin R) R x (principalLift (univ.map (h.index hx)) T v)
        ∂μ.map (placed (h.index hx))) =
      ∫ v, raw (box (side R) β A 0 .N) (inner R) R (0,0) (principalLift univ T v) ∂μ := by
  have hm : Measurable (fun v => raw (box d β A 0 .D) (origin R) R x
      (principalLift (univ.map (h.index hx)) T v)) :=
    (raw_meas _).comp principalLift_meas
  rw [integral_map (placed_meas (h.index hx)).aemeasurable hm.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ (h.index_raw hx))

end Cross.Room
end Debye
