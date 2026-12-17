import DBRatioResponseMark
import DBRatioRimEffect
import DBRatioGuard
import DBRatioSlitGreen
/-! Simultaneous old and new pin profile, with the same outer rim scale. -/

open MeasureTheory Finset Real
noncomputable section
namespace Debye.Slits
open Grid Shell Onsager Pins
variable {n m k : ℕ} {A d t M q a g c : ℝ} {b : Wall}
  {I J H : Finset (Site n)} {P : SquareBlock n m} {L : Finset (Fin m)}

open Poisson
open scoped Classical

def rim (I : Finset (Site n)) (N : ℝ) (p : Site n) :=
  if OnRim I p then N⁻¹ else 0

lemma rim_nn {N : ℝ} (hN : 0 ≤ N) (I : Finset (Site n)) (p : Site n) :
    0 ≤ rim I N p := by unfold rim;split <;> positivity

def stencil (P : SquareBlock n m) (G : RealBox (Site n)) (J : Finset (Site n))
    (x : Heights n) :=
  P.projection (extension G J (wipe P.points x))

lemma corner_near (P : SquareBlock n m) (hm : 0 < m) (p : Site n) :
    ∃ v : Site m, ∀ i : Site m,
      1 + Poisson.dist (node i) (node v) ≤ 2 * (1+Poisson.dist (node (P.put i)) (node p)) := by
  have hh : (univ : Finset (Site m)).Nonempty := ⟨(⟨0,hm⟩,⟨0,hm⟩),mem_univ _⟩
  obtain ⟨v,_,hv⟩ := exists_min_image univ
    (fun i => Poisson.dist (node (P.put i)) (node p)) hh
  refine ⟨v,fun i => ?_⟩
  have hx := Poisson.tri (node (P.put i)) (node p) (node (P.put v))
  rw [P.point_dist,dist_sym (node p)] at hx
  linarith only [hx,hv i (mem_univ _)]

lemma stencil_bound {N : ℝ} (hN : 0 < N) (hm : N ≤ m)
    (h : Admits (ground (box n d A t b) H) J) (ht : 0 ≤ t)
    (hi : J ⊆ P.points) (he : ∀ i∈J,groundedEnds i = 0)
    (p : Site n) (x y : Heights n) (hxy : ∀ j,j≠p → x j=y j) :
    ∃ v : Site m, ∀ i : Site m,
      |stencil P (ground (box n d A t b) H) J x i -
        stencil P (ground (box n d A t b) H) J y i| ≤
        16 * (rim P.points N p * |x p-y p|) * pointLoad v i := by
  have hm' : 0 < m := by exact_mod_cast hN.trans_le hm
  obtain ⟨v,hv⟩ := corner_near P hm' p
  refine ⟨v,fun i => ?_⟩
  have hc := rim_nn hN.le P.points p
  have hh := zero_le_one.trans (pointLoad_one v i)
  by_cases hp : p∈P.points
  · have hw : wipe P.points x = wipe P.points y := by
      funext j
      by_cases hj : j=p
      · simp [wipe,hj,hp]
      simp [wipe,hxy _ hj]
    unfold stencil
    rw [hw,sub_self,abs_zero]
    positivity
  have hw : wipe P.points x - wipe P.points y = (x p-y p) • Pi.single p (1:ℝ) := by
    funext j
    by_cases hj : j=p
    · simp [hj,wipe,hp]
    simp [wipe,hj,hxy j hj]
  obtain ⟨T,hT⟩ := ext_linear h
  unfold stencil SquareBlock.projection
  rw [←hT,←hT,←Pi.sub_apply,←map_sub,hw,map_smul,hT,Pi.smul_apply,smul_eq_mul,abs_mul]
  have hi' : P.put i ∈ P.points := mem_map.mpr ⟨i,mem_univ _,rfl⟩
  by_cases hnear : OnRim P.points p
  · have hs := ext_poisson P h ht hi he hp (P.put i) hi'
    have hd' := dist_nn (node i) (node v)
    simp only [rim,hnear,↓reduceIte]
    rw [pointLoad,←mul_div_assoc,le_div_iff₀ (by positivity)]
    have hx := (mul_le_mul_of_nonneg_left (hv i)
      (abs_nonneg (extension (ground (box n d A t b) H) J (Pi.single p 1) (P.put i))))
    have ha : 1 ≤ N⁻¹ * (m:ℝ) := by rwa [inv_mul_eq_div,one_le_div hN]
    linarith only [mul_le_mul_of_nonneg_left hx (abs_nonneg (x p-y p)),
      mul_le_mul_of_nonneg_left hs (abs_nonneg (x p-y p)),
      mul_le_mul_of_nonneg_right ha (abs_nonneg (x p-y p))]
  · have hne : P.put i ≠ p := fun hpi => hp (hpi ▸ hi')
    rw [ext_unseen h hi hp hnear,Pi.single_eq_of_ne hne,abs_zero,mul_zero]
    positivity

end Debye.Slits
