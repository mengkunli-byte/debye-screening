import DBMarked
/-!
# Exact simultaneous local marking on separated sets of bonds

This is conditional independence given the complete field, not
independence in the interacting Gibbs law.
-/
open Finset
open scoped Classical
noncomputable section
namespace Debye.Bond

variable {ι κ : Type*}

def mass (q : ι → ℝ) (G H : Finset ι) :=
  (∏ i ∈ H, q i) * ∏ i ∈ G \ H, (1-q i)

def eval (q : ι → ℝ) (G : Finset ι) (f : Finset ι → ℝ) :=
  ∑ H ∈ G.powerset, mass q G H * f H

lemma whole (q : ι → ℝ) (G : Finset ι) : eval q G (fun _ => 1) = 1 := by
  have h := prod_add q (fun i => 1-q i) G
  simpa only [eval,mass,add_sub_cancel,prod_const_one,mul_one,
    add_sub_cancel_right,show ∀ i, q i+(1-q i)=1 from fun i => by ring] using h.symm

lemma split_sum {X Y : Finset ι} (h : Disjoint X Y) (f : Finset ι → ℝ) :
    ∑ Z ∈ (X ∪ Y).powerset, f Z =
       ∑ A ∈ X.powerset, ∑ B ∈ Y.powerset, f (A ∪ B) := by
  rw [← sum_product']
  symm
  apply sum_bij (fun p _ => p.1 ∪ p.2)
  · intro p hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hu) (mem_powerset.mp hv))
  · intro p hp r hr he
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
    obtain ⟨hr₁,hr₂⟩ := mem_product.mp hr
    have hs {P Q : Finset ι} (hP : P ∈ X.powerset) (hQ : Q ∈ Y.powerset) :
        (P ∪ Q) ∩ X = P ∧ (P ∪ Q) ∩ Y = Q := by
      have hu : P ⊆ X := mem_powerset.mp hP
      have hv : Q ⊆ Y := mem_powerset.mp hQ
      have hd := disjoint_left.mp h
      constructor <;> ext i <;> simp only [mem_inter,mem_union] <;>
        grind
    have hi := hs hp₁ hp₂
    rw [he] at hi
    exact Prod.ext (hi.1.symm.trans (hs hr₁ hr₂).1) (hi.2.symm.trans (hs hr₁ hr₂).2)
  · intro Z hZ
    refine ⟨(Z∩X,Z∩Y),mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩,?_⟩
    exact (inter_union_distrib_left Z X Y).symm.trans (inter_eq_left.mpr (mem_powerset.mp hZ))
  · intro p _
    rfl

lemma split_mass (q : ι → ℝ) {X Y A B : Finset ι} (h : Disjoint X Y)
    (ha : A ⊆ X) (hb : B ⊆ Y) :
    mass q (X∪Y) (A∪B) = mass q X A * mass q Y B := by
  have he : (X∪Y) \ (A∪B) = (X\A)∪(Y\B) := by
    have hd := disjoint_left.mp h
    ext i
    simp only [mem_sdiff,mem_union]
    grind
  unfold mass
  rw [he,prod_union (Disjoint.mono ha hb h),
    prod_union (Disjoint.mono sdiff_subset sdiff_subset h)]
  ring

lemma split_eval (q : ι → ℝ) {X Y : Finset ι} (h : Disjoint X Y)
    (f g F : Finset ι → ℝ) (he : ∀ A ⊆ X, ∀ B ⊆ Y, F (A∪B) = f A*g B) :
    eval q (X∪Y) F = eval q X f * eval q Y g := by
  unfold eval
  rw [split_sum h,sum_mul]
  refine sum_congr rfl fun A ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun B hb => ?_
  rw [split_mass q h (mem_powerset.mp ha) (mem_powerset.mp hb),
    he A (mem_powerset.mp ha) B (mem_powerset.mp hb)]
  ring

theorem factor (q : ι → ℝ) (G : Finset ι) (T : Finset κ)
    (W : κ → Finset ι) (f : κ → Finset ι → ℝ)
    (hs : ∀ x ∈ T, W x ⊆ G)
    (hd : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (W x) (W y)) :
    eval q G (fun S => ∏ x ∈ T, f x (S ∩ W x)) = ∏ x ∈ T, eval q (W x) (f x) := by
  induction T using Finset.induction_on generalizing G with
  | empty => simp only [prod_empty,whole]
  | @insert x T hx ih =>
    have hu := hs x (mem_insert_self _ _)
    have hv (y : κ) (hy : y ∈ T) : Disjoint (W x) (W y) :=
      hd x (mem_insert_self _ _) y (mem_insert_of_mem hy) (by rintro rfl; contradiction)
    have hY (y : κ) (hy : y ∈ T) : W y ⊆ G \ W x := by
      intro i hi
      exact mem_sdiff.mpr ⟨hs y (mem_insert_of_mem hy) hi,disjoint_left.mp (hv y hy).symm hi⟩
    have ht := ih (G \ W x) hY (fun y hy z hz =>
      hd y (mem_insert_of_mem hy) z (mem_insert_of_mem hz))
    rw [prod_insert hx,← ht]
    let F := fun S => ∏ z ∈ insert x T, f z (S ∩ W z)
    have he (A) (ha : A ⊆ W x) (B) (hb : B ⊆ G \ W x) :
        F (A∪B) = f x A * ∏ z ∈ T, f z (B ∩ W z) := by
      have he₁ : (A∪B)∩W x = A := by
        ext i
        have hv' (hi : i ∈ B) := (mem_sdiff.mp (hb hi)).2
        simp only [mem_inter,mem_union]
        grind
      unfold F
      rw [prod_insert hx,he₁]
      congr 1
      refine prod_congr rfl fun y hy => ?_
      have ht' : (A∪B)∩W y = B∩W y := by
        ext i
        have hv' := disjoint_left.mp (hv y hy)
        simp only [mem_inter,mem_union]
        grind
      rw [ht']
    have hh := split_eval q (show Disjoint (W x) (G \ W x) from disjoint_sdiff_self_right)
       (f x) (fun B => ∏ z ∈ T, f z (B ∩ W z)) F he
    rw [union_sdiff_of_subset hu] at hh
    exact hh

end Debye.Bond
