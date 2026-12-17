import DBRatioSquare
open Finset
noncomputable section
namespace Debye

theorem RealBox.caccioppoli {ι : Type} [Fintype ι] (B : RealBox ι) (χ p : ι → ℝ) :
    B.q (χ*p) = B.polar p (χ^2*p) + B.K *
      (∑ e ∈ B.bonds, (χ e.1 - χ e.2)^2 * p e.1 * p e.2) := by
  rw [q,polar,add_assoc,mul_sum,←sum_add_distrib]
  simp only [Pi.mul_apply,Pi.pow_apply]
  exact congrArg₂ _ (sum_congr rfl fun i _ => by ring) (sum_congr rfl fun i _ => by ring)

namespace Grid
open Poisson
variable {n k : ℕ} (P : SquareBlock n k) {d : ℝ}

theorem SquareBlock.restore (g : Heights n) (hg : ∀ i, i ∉ P.points → g i = 0) :
    P.inject (g ∘ P.put) = g := by
  funext i
  by_cases hi : i ∈ P.points
  · obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    rw [inject_put]; rfl
  rw [inject_out _ _ _ hi,hg i hi]

theorem SquareBlock.restricted_zero (hd : 0 < d) (A : ℝ) (x g : Heights n)
    (hg : ∀ i, i ∉ P.points → g i = 0) :
    (box n d A 0 .D).polar (P.lift d x) g = 0 := by
  rw [← P.restore g hg]
  exact P.lift_ortho hd A _ _

lemma step_dist {i j : Site n} (h : step i j) :
    Poisson.dist (node i) (node j) = 1 := by
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · simp [Poisson.dist,node,h2,←h1]
  · simp [Poisson.dist,node,h1,←h2]

lemma dist_sym (x y : Point) : Poisson.dist x y = Poisson.dist y x := by
  simp only [Poisson.dist,abs_sub_comm ((y.1):ℝ),abs_sub_comm ((y.2):ℝ)]

lemma edge_cap {f : Site n × Site n → ℝ} {P : Finset (Site n)} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i j, step i j → f (i,j) ≠ 0 → i ∈ P ∧ f (i,j) ≤ C) :
    (∑ e ∈ bonds n, f e) ≤ P.card * (2*C) := by
  let g (i : Site n) := if i ∈ P then C else 0
  have hg (i : Site n) : 0 ≤ g i := by unfold g; split <;> positivity
  have h1 (i : Site n) :
      (∑ j : Site n, if step i j then f (i,j) else 0) ≤ 2*g i := by
    let D := univ.filter (step i)
    have hd : D.card ≤ 2 := by
      apply le_trans (card_le_card_of_injOn
        (fun j : Site n => decide (i.1.val+1=j.1.val)) (t:=univ) (fun _ _ => mem_univ _) ?_)
      · simp
      intro j hj k hk he
      have hs := (mem_filter.mp hj).2
      have ht := (mem_filter.mp hk).2
      have he' : i.1.val+1=j.1.val ↔ i.1.val+1=k.1.val := by simpa using he
      unfold step at hs ht
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    rw [←sum_filter]
    calc
      _ ≤ ∑ _j ∈ D, g i := sum_le_sum (by
        intro j hj
        by_cases hx : f (i,j) = 0
        · exact hx.trans_le (hg i)
        obtain ⟨hu,hv⟩ := hf i j (mem_filter.mp hj).2 hx
        simpa [g,hu] using hv)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (hg i)
  rw [bonds,sum_filter,Fintype.sum_prod_type]
  refine (sum_le_sum (s:=univ) (fun i _ => h1 i)).trans_eq ?_
  have hu : univ.filter (· ∈ P) = P := by ext; simp
  simp only [←mul_sum,g,←sum_filter,hu,sum_const,nsmul_eq_mul]
  ring

end Grid
end Debye
