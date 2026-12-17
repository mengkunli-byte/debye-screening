import DBRatioInject

/-! The harmonic lift of arbitrary boundary data and the
point-source estimate in the true grid, at finite mesh. -/
open Finset
open scoped Classical
noncomputable section
namespace Debye.Grid.SquareBlock
open Poisson

variable {n k : ℕ} (P : SquareBlock n k) {d : ℝ}

def correct (d : ℝ) (x : Heights n) : Heights k :=
  (box k d 0 0 .D).solve (((box n d 0 0 .D).action x).comp P.inject)

def lift (d : ℝ) (x : Heights n) : Heights n := x - P.inject (P.correct d x)

lemma lift_out (d : ℝ) (x : Heights n) (i : Site n) (hi : i ∉ P.points) :
    P.lift d x i = x i := by simp [lift,inject_out _ _ i hi]

lemma lift_ortho (hd : 0 < d) (A : ℝ) (x : Heights n) (v : Heights k) :
    (box n d A 0 .D).polar (P.lift d x) (P.inject v) = 0 := by
  let B := box n d 0 0 .D
  change B.polar (P.lift d x) _ = 0
  rw [lift,← RealBox.action_apply,map_sub,LinearMap.sub_apply,RealBox.action_apply B,
    RealBox.action_apply B]
  rw [show B = box n d 0 0 .D by rfl,P.polar_inject _ _ 0,correct,
    RealBox.polar_solve _ (grounded _ d _ _ .D hd le_rfl (Or.inl rfl))]
  exact sub_self _

lemma lift_equation (hd : 0 < d) (x : Heights n) (i : Site n) (hi : i ∈ P.points) :
    4*P.lift d x i = four (zeroExt (P.lift d x)) (node i) := by
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  have he := P.lift_ortho hd 0 x (Pi.single j 1)
  rw [polar_lap,← P.restrict_sum
    (fun i => lap (zeroExt (P.lift d x)) (node i) * P.inject (Pi.single j 1) i)
    (fun i hi => by rw [inject_out _ _ i hi,mul_zero])] at he
  have hk : 0 < stiffness d := by unfold stiffness; positivity
  simp only [inject_put,Pi.single_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,↓reduceIte,
    mul_eq_zero,hk.ne',false_or,lap,zeroExt_node,sub_eq_zero] at he
  exact he

def region := P.points.image node

theorem axis {p : Site n} (hp : p ∉ P.points) :
    Barr P.region (node p) := by
  rw [P.inside] at hp
  apply by_axis
  simp only [region,forall_mem_image,node,Nat.cast_lt]
  rcases lt_or_ge p.1.val P.lo.1 with h|h
  · exact Or.inl (fun _ hi => h.trans_le ((P.inside _).mp hi).1)
  rcases lt_or_ge p.1.val (P.lo.1+k) with h'|h'
  · rcases lt_or_ge p.2.val P.lo.2 with hu|hu
    · exact Or.inr (Or.inr (Or.inl (fun _ hi => hu.trans_le ((P.inside _).mp hi).2.2.1)))
    have hv : P.lo.2 + k ≤ p.2.val := by omega
    exact Or.inr (Or.inr (Or.inr (fun _ hi => ((P.inside _).mp hi).2.2.2.trans_le hv)))
  exact Or.inr (Or.inl (fun _ hi => ((P.inside _).mp hi).2.1.trans_le h'))

def response (d : ℝ) (p : Site n) := P.lift d (Pi.single p 1)

theorem response_estimate (hd : 0 < d) {p : Site n} (hp : p ∉ P.points)
    (i : Site n) (hi : i ∈ P.points) :
    |P.response d p i| * (1+Poisson.dist (node i) (node p)) ≤ 8 := by
  let f := zeroExt (P.response d p)
  have h : ∀ i ∈ P.region, 4 * f i = four f i := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [show f (node j) = P.response d p j from zeroExt_node _ _]
    exact P.lift_equation hd _ j hj
  have h1 : f (node p) = 1 := by simp [f,response,P.lift_out _ _ p hp]
  have h2 : ∀ i, i ∉ P.region → i ≠ node p → f i = 0 := by
    intro u hu he
    by_cases hc : ∃ i : Site n,u = node i
    · obtain ⟨a,rfl⟩ := hc
      have ha : a ∉ P.points := fun h => hu (mem_image_of_mem _ h)
      have hap : a ≠ p := by exact fun h => he (congrArg node h)
      simp [f,response,P.lift_out _ _ a ha,hap]
    push Not at hc
    exact zeroExt_out _ _ hc
  simpa [f] using harmonic_bound (P.axis hp) h h1 h2 _ (mem_image_of_mem _ hi)

end Debye.Grid.SquareBlock
