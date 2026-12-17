import DBWindGrad
import DBWindCompare

/-! The actual room embeddings carry each inner and outer trace. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Cross
open Grid Pins Pins.Reindex
variable {m n R N d : ℕ} {β A r K : ℝ} {C : RealBox (Site d)}
    {T H O V J : Finset (Site m)} {f : Heights d → ℝ} {x : Cell}

namespace Room
variable (h : Room d R n) (hx : x ∈ square n) {o : ℕ}

lemma index_match (β A : ℝ) :
    Match (h.index hx) (box d β A 0 .D) (box (side R) β A 0 .N) := by
  refine ⟨rfl,fun _ => rfl,?_⟩
  ext a
  constructor
  · intro ha
    obtain ⟨hb,hu,hv⟩ := mem_filter.mp ha
    obtain ⟨i,_,hi⟩ := mem_map.mp hu
    obtain ⟨j,_,hj⟩ := mem_map.mp hv
    refine mem_map.mpr ⟨(i,j),(mem_bonds _).mpr ((h.index_step hx i j).mp ?_),Prod.ext hi hj⟩
    rw [hi,hj]
    exact (mem_bonds a).mp hb
  intro ha
  obtain ⟨a,hb,rfl⟩ := mem_map.mp ha
  exact mem_filter.mpr ⟨(mem_bonds _).mpr ((h.index_step hx _ _).mpr ((mem_bonds _).mp hb)),
    mem_map_of_mem _ (mem_univ _),mem_map_of_mem _ (mem_univ _)⟩

lemma index_inner (i : Site (side R)) : groundedEnds (h.index hx i) = 0 := by
  have := h.space
  have := h.pos
  obtain ⟨hu,hv⟩ := (square_mem _ _).mp hx
  have ha := Nat.mul_le_mul_right R hu
  have hb := Nat.mul_le_mul_right R hv
  have hc := i.1.isLt
  have hd := i.2.isLt
  unfold side at hc hd
  simp only [groundedEnds,fst_val,snd_val]
  simp only [show R+x.1*R+i.1.val ≠ 0 by omega,
    show R+x.1*R+i.1.val+1 ≠ d by omega,show R+x.2*R+i.2.val ≠ 0 by omega,
    show R+x.2*R+i.2.val+1 ≠ d by omega,↓reduceIte]

lemma step_close (ho : o ≤ 16*R) {u v : Site d}
    (hu : u ∈ (chamber R o).map (h.index hx))
    (he : Grid.step u v ∨ Grid.step v u) : v ∈ univ.map (h.index hx) := by
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
  have hg := (mem_filter.mp hi).2
  rw [local_rad] at hg
  simp only [Grid.step,fst_val,snd_val] at he
  unfold Nat.dist at hg
  refine mem_map.mpr ⟨(⟨v.1.val-(R+x.1*R),by unfold side; omega⟩,
    ⟨v.2.val-(R+x.2*R),by unfold side; omega⟩),mem_univ _,?_⟩
  apply Prod.ext <;> apply Fin.ext <;> simp only [fst_val,snd_val] <;> omega

lemma inside (β A : ℝ) (ho : o ≤ 16*R) :
    Inside (h.index hx) (box d β A 0 .D) (box (side R) β A 0 .N) (chamber R o) := by
  refine ⟨h.index_match hx β A,?_,?_⟩
  · intro i _
    simp [box,h.index_inner hx]
  intro e he
  have hs := (mem_bonds _).mp he
  exact ⟨fun hu => h.step_close hx ho hu (Or.inl hs),
    fun hv => h.step_close hx ho hv (Or.inr hs)⟩

lemma core_pad : core d (origin R) R x ⊆ (pad R).map (h.index hx) := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_map.mp (h.index_core hx hi)
  have hc := (h.index_collar hx j).mp (mem_filter.mp hi).2
  apply mem_map_of_mem
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [local_rad]
  simp only [collar,inner] at hc
  unfold Nat.dist
  omega

variable {L : Finset Cell} (hl : L ⊆ square n) (ha : Apart L)

def quilter : Quilt (Site d) L where
  D i := univ.map (h.index (hl i.2))
  T i := (pad R).map (h.index (hl i.2))
  p i := h.index (hl i.2) (centerPin R)
  core _ := mem_map_of_mem _ (in_pad R)
  inner _ := map_subset_map.mpr (subset_univ _)
  apart i j hij := h.index_separate _ _ (ha _ i.2 _ j.2 (fun e => hij (Subtype.ext e)))

lemma places (hf : PeriodicCore (origin R) R (Real.pi/4) x f) :
    TestOn f ((pad R).map (h.index hx)) := by
  refine ⟨hf.meas,fun v => (hf.bound v).1,fun v => (hf.bound v).2,?_⟩
  intro u v he
  exact hf.local_shift v u 0 (fun i hi => by simpa using he i (h.core_pad hx hi))

lemma shift (hf : PeriodicCore (origin R) R (Real.pi/4) x f)
    (u v : Heights d) (k : ℤ) (he : ∀ j∈(pad R).map (h.index hx), v j = u j+2*Real.pi*k) :
    f v = f u := by
  refine hf.local_shift u v k (fun j hj => ?_)
  rw [he _ (h.core_pad hx hj)]
  ring

end Room

end Debye.Cross
