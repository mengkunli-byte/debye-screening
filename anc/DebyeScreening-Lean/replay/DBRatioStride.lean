import DBRatioStage

/-! Averaging over distinct shells cancels the single-rim factor of N. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Slits
open Grid Grid.Poisson Pins
variable {n m N R : ℕ} {d A t : ℝ} {b : Wall} {H X : Finset (Site n)}
   {c i j : Site n} {P : SquareBlock n m} {B : RealBox (Site n)}

open scoped Classical

variable {e : Site n} {S T : ℕ} {D : ℝ}
def index (t : Fin N) := 3*N + t.val
def side (t : Fin N) := 2*index t + 1

def allow (c : Site n) (N : ℕ) (D : ℝ) (i : Site n) :=
  if rangeOf c i ≤ 6*N then D else 0

def visit (P : SquareBlock n m) (N : ℕ) (D : ℝ) (i : Site n) :=
  if OnRim P.points i then (N:ℝ)*D else 0

lemma allow_nn (c : Site n) (N : ℕ) (hD : 0 ≤ D) : 0 ≤ allow c N D := by
  intro i;unfold allow;split <;> first | exact hD | exact le_rfl

lemma visit_nn (P : SquareBlock n m) (N : ℕ) (hD : 0 ≤ D) : 0 ≤ visit P N D := by
  intro i;unfold visit;split <;> positivity

lemma visit_eq (hN : 0 < N) (P : SquareBlock n m) (D : ℝ) :
    (fun i => ((N:ℝ)⁻¹)^2*visit P N D i) =
      (fun i => D*rim P.points N i) := by
  ext i
  unfold visit rim
  split
  · field_simp
  · ring

lemma visit_cost (W : ∀ t : Fin N,SquareBlock n (side t))
    (hw : ∀ t : Fin N,RingBox (W t) c (index t) N) (hD : 0 ≤ D) (i : Site n) :
    (∑ t : Fin N,visit (W t) N D i) ≤ (N:ℝ)*allow c N D i := by
  by_cases h : ∃ t : Fin N,OnRim (W t).points i
  · obtain ⟨t,ht⟩ := h
    have hh := (hw t).rim_value ht
    have hu : rangeOf c i ≤ 6*N := by unfold index at hh;omega
    rw [sum_eq_single_of_mem t (mem_univ _)]
    · simp [visit,allow,ht,hu]
    intro s _ he
    have hn : ¬ OnRim (W s).points i := by
      intro hs
      have h' := (hw s).rim_value hs
      unfold index at h' hh
      apply he
      exact Fin.ext (by omega)
    simp [visit,hn]
  · push Not at h
    simp only [visit,h,↓reduceIte,sum_const_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (allow_nn c N hD i)

lemma RingBox.inside (u : RingBox P c R N) (hx : ∀ i∈X,rangeOf c i ≤ N) :
    X ⊆ P.points := by
  intro i hi
  exact u.mem.mpr ((hx i hi).trans (by have := u.small;omega))

lemma ring_split (u : RingBox P c R N) {W : SquareBlock n T}
    (v : RingBox W e S N) (hb : B.bonds ⊆ bonds n) (hce : 10*N ≤ rangeOf c e) :
    Split B P.points W.points := by
  have hc := u.large
  have he := v.large
  have hn := u.pos
  have hr (i : Site n) (hi : i ∈ P.points) (hj : rangeOf e i ≤ S+1) : False := by
    have h₁ := range_le.mp (u.mem.mp hi)
    have h₂ := range_le.mp hj
    have hs : rangeOf c e ≤ R+S+1 := by rw [range_le];omega
    omega
  refine ⟨disjoint_left.mpr (fun {i} hi hj => hr i hi ((v.mem.mp hj).trans (Nat.le_succ _))),
    fun f hf hi hj => hr _ hi ?_,fun f hf hi hj => hr _ hi ?_⟩
  · have := close_step e ((mem_bonds _).mp (hb hf))
    exact this.1.trans (Nat.add_le_add_right (v.mem.mp hj) _)
  · have := close_step e ((mem_bonds _).mp (hb hf))
    exact this.2.trans (Nat.add_le_add_right (v.mem.mp hj) _)

end Debye.Slits
