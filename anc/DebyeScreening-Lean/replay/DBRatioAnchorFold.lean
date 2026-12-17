import DBRatioAnchorTurn
import DBPinOffer

/-! Any measurable choice of a common integer winding gives a lower
bound for the integral over the full real field. In particular no
Jacobian, topological multiplicity or second angle is charged. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Slits
open Grid Grid.Poisson Pins RealBox Shell
open scoped Classical
variable {n m N R : ℕ} {d A t : ℝ} {b : Wall} {H X : Finset (Site n)}
   {c i j : Site n} {P : SquareBlock n m} {B : RealBox (Site n)}

variable {p : Site n} {I : Finset (Site n)}


theorem strip_select (p : Site n) (k : Heights n → ℤ) (hk : Measurable k)
    {f g : Heights n → ℝ} (hi : Integrable f) (hf : ∀ x,0≤f x)
    (hg : IntegrableOn g (strip p))
    (he : ∀ x, g x = f (fun i => x i+2*Real.pi*(k x:ℝ))) :
    (∫ x in strip p,g x) ≤ ∫ x,f x := by
  let v := fun j : ℤ => (fun _ : Site n => 2*Real.pi*(j:ℝ))
  let L := fun j => strip p ∩ {x | k x=j}
  let T := fun j => {x : Heights n | x-v j ∈ strip p}
  have hm j : MeasurableSet (L j) := (strip_meas p).inter (measurableSet_eq_fun hk measurable_const)
  have hd : Pairwise (fun i j => Disjoint (L i) (L j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact hij ((show k x = i from hi.2).symm.trans hj.2)
  have hu : (⋃ j,L j) = strip p := by
    ext x
    simp [L]
  have hM j : MeasurableSet (T j) := (measurable_id.sub_const (v j)) (strip_meas p)
  have hc (x : Heights n) : ∃! j, x ∈ T j := by
    change ∃! j : ℤ, x p - 2*Real.pi*(j:ℝ) ∈ Set.Ioc 0 (2*Real.pi)
    simpa only [zsmul_eq_mul,zero_add,mul_comm _ (2*Real.pi)] using
      existsUnique_sub_zsmul_mem_Ioc Real.two_pi_pos (x p) 0
  have hD : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hi hj => hij ((hc x).unique hi hj)
  have hU : (⋃ j,T j) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (hc x).exists
  have h1 := hasSum_integral_iUnion hm hd (show IntegrableOn g (⋃ j,L j) by rwa [hu])
  have h2 := hasSum_integral_iUnion hM hD (hi.integrableOn (s:=⋃ j,T j))
  rw [hu] at h1
  rw [hU,setIntegral_univ] at h2
  apply hasSum_le _ h1 h2
  intro j
  have ht : (∫ x in strip p,f (x+v j)) = ∫ x in T j,f x := by
    rw [← integral_indicator (strip_meas p),← integral_indicator (hM j),
      ← integral_add_right_eq_self ((T j).indicator f) (v j)]
    congr 1
    ext x
    by_cases hx : x ∈ strip p <;> simp [Set.indicator,T,hx]
  rw [←ht]
  have hh : Set.EqOn g (fun x => f (x+v j)) (L j) := by
    intro x hx
    rw [he,show k x=j from hx.2]
    rfl
  rw [setIntegral_congr_fun (hm j) hh]
  exact setIntegral_mono_set
    ((measurePreserving_add_right volume (v j)).integrable_comp_of_integrable hi).integrableOn
    (ae_of_all _ fun _ => hf _) Set.inter_subset_left.eventuallyLE

lemma offer_turn (p : Site n) (hd : 0<d) (ha : 0 ≤ A)
    (hm : 0<m) (h : Admits (box n d A 0 .N) P.points) (hx : X ⊆ P.points) (hn : X.Nonempty) :
    stripZ p d A * (∫ x,offer (box n d A 0 .N) P.points X
      (lifted P (box n d A 0 .N) x) ∂freeLaw p d A) ≤
      fibre (box n d A 0 .N) Xᶜ 0 := by
  let B := box n d A 0 .N
  let F := fun x => offer B P.points X (lifted P B x) / rat B P.points X
  have hb := h.offer_bounds (fun _ => ha) hx
  have hr : 0 < rat B P.points X := (hb 0).1.trans_le (hb 0).2
  have he : Measurable F := ((borel_offer B P.points X).comp (lifted_meas P h)).div_const _
  have hp (x : Heights n) (k : ℤ) : F (fun i => x i+2*Real.pi*k) = F x := by
    simp only [F,B,lifted_period hm h]
  have hf (x) : 0 ≤ F x ∧ F x ≤ 1 :=
    ⟨div_nonneg (hb _).1.le hr.le,(div_le_one hr).mpr (hb _).2⟩
  have hg : IntegrableOn (fun x => B.weight x * F x) (strip p) :=
    bounded_product (strip_int p hd ha) he (fun x => by rw [abs_of_nonneg (hf x).1];exact (hf x).2)
  have hs := h.offer_integral (fun _ => ha) hx (Cross.free_admit hd A X hn)
  have hh := strip_select p (turn P B) (turn_meas P h) (hs.1.div_const (rat B P.points X))
    (fun x => div_nonneg (mul_nonneg (hb x).1.le (B.weight_nonneg _)) hr.le) hg (by
      intro x
      change B.weight x * F x = offer B P.points X (lifted P B x) * B.weight (lifted P B x) / _
      unfold F B
      rw [lifted_weight,←mul_div_assoc,mul_comm])
  rw [strip_eval p hd ha F he hp hf,integral_div,integral_div,hs.2,←mul_div_assoc] at hh
  exact (div_le_div_iff_of_pos_right hr).mp hh

end Debye.Slits
