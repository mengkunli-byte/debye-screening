import DBRatioReady
import DBRatioScan

open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Slits
open Grid Pins

variable {n N ℓ : ℕ} {d A t bK M Z V : ℝ} {b : Wall} {H X J U : Finset (Site n)}
   {c i j : Site n} {Q : Vessel (Site n)} {B D : RealBox (Site n)}

variable {ξ κ : Type} [Fintype ξ] [Fintype κ]
    {W : ℕ → ℕ → ℝ} {r s : ℕ} {f : ξ → Site n} {g : κ → Site n}

theorem contours (X : ξ → Finset (Site n)) (Y : κ → Finset (Site n))
    (h : Config N d bK M Z t A)
    (hf : ∀ i, Ready Q.B H (H ∪ bank X ∪ bank Y) (X i) (f i) N ℓ d V t A b)
    (hg : ∀ i, Ready Q.B H (H ∪ bank X ∪ bank Y) (Y i) (g i) N ℓ d V t A b)
    (hfg : ∀ i j, 10*N ≤ rangeOf (f i) (g j)) (hh : H.Nonempty)
    (hr : D.Grounded)
    (h₀ : W r s = Q.amount H) (h₁ : W (r+1) s = Q.amount (H ∪ bank X))
    (h₂ : W r (s+1) = Q.amount (H ∪ bank Y))
    (h₃ : W (r+1) (s+1) = Q.amount (H ∪ bank X ∪ bank Y))
    (hl : ∀ x ∉ H,∀ y ∉ H, fieldCov (ground Q.B H).law x y ≤ fieldCov D.law x y) :
    Contours W r s (invoice f N (price d bK M Z V ℓ)) (invoice g N (price d bK M Z V ℓ))
      (current D hr (((N:ℝ)⁻¹)^2) (sq_nonneg _)).kernel := by
  let F := fun i j => Q.amount (H ∪ part X i ∪ part Y j)
  let u := price d bK M Z V ℓ
  have hu : 0≤u := price_nn h.small h.strength _ _ _ _
  refine ⟨Fintype.card ξ,Fintype.card κ,F,rateAt f N u,rateAt g N u,
    ?_,?_,?_,?_,(fun i _ => rateAt_nn f N hu i),(fun j _ => rateAt_nn g N hu j),
    (fun i => (rateAt_sum f N u i).le),(fun j => (rateAt_sum g N u j).le),?_⟩
  · simp only [F,h₀,part_start,union_empty]
  · simp only [F,h₁,part_start,part_end,union_empty]
  · simp only [F,h₂,part_start,part_end,union_empty]
  · simp only [F,h₃,part_end]
  intro i hi j hj
  let I := H ∪ part X i ∪ part Y j
  let a := (Fintype.equivFin ξ).symm ⟨i,hi⟩
  let c := (Fintype.equivFin κ).symm ⟨j,hj⟩
  have hI : H ⊆ I := Subset.trans subset_union_left subset_union_left
  have hU : I ⊆ H ∪ bank X ∪ bank Y :=
    union_subset_union (union_subset_union (Subset.refl H) (part_sub X i)) (part_sub Y j)
  have hx : I ∪ X a ⊆ H ∪ bank X ∪ bank Y := union_subset hU fun _ hx =>
    mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ a,hx⟩))
  have hy : I ∪ Y c ⊆ H ∪ bank X ∪ bank Y := union_subset hU fun _ hy =>
    mem_union_right _ (mem_biUnion.mpr ⟨c,mem_univ c,hy⟩)
  have fx := (hf a).localize h hh hI hx
  have gy := (hg c).localize h hh hI hy
  simp only [rateAt,dite_eq_left hi,dite_eq_left hj]
  apply fx.averaged gy (hfg a c) (hh.mono hI) hr rfl
  · unfold F I a
    rw [part_add X hi]
    congr 1
    ext; simp only [mem_union]; tauto
  · unfold F I c
    rw [part_add Y hj,← union_assoc _ (part Y j) (Y _)]
  · unfold F I a c
    rw [part_add X hi,part_add Y hj]
    congr 1
    ext; simp only [mem_union]; tauto
  intro x hx y hy
  exact (ground_site_le (Q.interior H hh) hI hx hy).trans
    (hl x (fun h => hx (hI h)) y (fun h => hy (hI h)))

end Debye.Slits
