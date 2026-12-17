import DBPinSegment

/-! The population of horizontal traces is required only to have pairwise
disjoint carrier squares, not to be spread deterministically at all scales. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid
open RealBox Shell Pins
variable {n k m : ℕ} {d z bK C A : ℝ}

structure Pool (m n k : ℕ) where
  box : Fin k → SquareBlock m n
  row : Fin n
  large : 0 < k
  disj : ∀ i j,i ≠ j → Disjoint (box i).points (box j).points

namespace Pool
variable (P : Pool m n k)
include P in
lemma side : n ≤ m := (P.box ⟨0,P.large⟩).le

def seen (i : Fin k) := (P.box i).sites P.row
def read (i : Fin k) := (P.box i).probeRow P.row

lemma energy (x : Heights m) :
    (∑ i, grad (x ∘ (P.box i).put)) ≤ grad x := by
  let f (z : Fin k × (Site n × Site n)) :=
    ((P.box z.1).put z.2.1,(P.box z.1).put z.2.2)
  change (∑ i, ∑ e ∈ bonds n, diffCost x (f (i,e))) ≤ _
  rw [←sum_product']
  apply cost_inj x f
  · rintro ⟨i,e⟩ he
    have h : e ∈ bonds n := (mem_product.mp he).2
    rw [mem_bonds,step] at h ⊢
    have h1 (a : Site n) : ((P.box i).put a).1.val = (P.box i).lo.1 + a.1.val := rfl
    have h2 (a : Site n) : ((P.box i).put a).2.val = (P.box i).lo.2 + a.2.val := rfl
    simp only [f,h1,h2]
    omega
  rintro ⟨i,e⟩ _ ⟨j,q⟩ _ he
  have he' : (P.box i).put e.1 = (P.box j).put q.1 := congrArg Prod.fst he
  have hij : i = j := by
    by_contra hn
    exact disjoint_left.mp (P.disj i j hn) (show (P.box i).put e.1 ∈ (P.box i).points
      from mem_map.mpr ⟨_,mem_univ _,rfl⟩) (mem_map.mpr ⟨_,mem_univ _,he'.symm⟩)
  subst j
  exact Prod.ext rfl (Prod.ext ((P.box i).put.injective he')
    ((P.box i).put.injective (congrArg Prod.snd he)))

def avg (v : Fin k → Heights m) : Heights m :=
  fun i => (∑ j, v j i) / k

include P in
lemma avg_total (v : Fin k → Heights m) (a : ℝ) (h : ∀ j, (∑ i,v j i) = a) :
    (∑ i, avg v i) = a := by
  have hk := P.large
  simp only [avg,←sum_div]
  rw [sum_comm]
  simp only [h,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  field_simp

lemma avg_read (v : Fin k → Heights m) (x : Heights m) :
    fieldSum (avg v) x = (∑ j, fieldSum (v j) x) / k := by
  simp only [fieldSum,avg,div_mul_eq_mul_div,←sum_div,sum_mul]
  rw [sum_comm]

def rem := avg fun i => (P.box i).remVolt P.row
def bulk := avg fun i => (P.box i).vec

lemma rem_zero : (∑ i,P.rem i) = 0 :=
  P.avg_total _ 0 fun i => (P.box i).rem_zero _

lemma bulk_total : (∑ i,P.bulk i) = 1 :=
  P.avg_total _ 1 fun i => (P.box i).sum_vec P.row.pos

lemma rem_energy (x : Heights m) :
    (fieldSum P.rem x)^2 ≤ (1/(k:ℝ)) * grad x := by
  have hk := P.large
  rw [rem,avg_read,div_pow]
  have hj := sum_range_cs univ (fun i => fieldSum ((P.box i).remVolt P.row) x)
  rw [card_univ,Fintype.card_fin] at hj
  have hu := (sum_le_sum (s:=univ) fun i _ => (P.box i).rem_grad P.row x).trans
    (P.energy x)
  apply (div_le_div_of_nonneg_right (hj.trans (mul_le_mul_of_nonneg_left hu
    (Nat.cast_nonneg _))) (sq_nonneg _)).trans_eq
  field_simp

lemma bulk_top (u : Site m) : P.bulk u ≤ ((n:ℝ)^2)⁻¹ / k := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [SquareBlock.vec,←sum_filter]
  apply sum_of_single _ (by positivity) _ (fun _ _ => le_rfl)
  intro i hi j hj
  by_contra h
  exact disjoint_left.mp (P.disj i j h) (mem_filter.mp hi).2 (mem_filter.mp hj).2

lemma bulk_norm : (∑ i,(P.bulk i)^2) ≤ ((n:ℝ)^2)⁻¹ / k := by
  have hn (u : Site m) : 0 ≤ P.bulk u :=
    div_nonneg (sum_nonneg fun i _ => (P.box i).vec_nonneg u) (Nat.cast_nonneg _)
  apply (sum_le_sum (s:=univ) fun u _ => (show (P.bulk u)^2 ≤ ((n:ℝ)^2)⁻¹ / k * P.bulk u
    from by rw [sq];exact mul_le_mul_of_nonneg_right (P.bulk_top u) (hn u))).trans_eq
  rw [←mul_sum,P.bulk_total,mul_one]

include P in
lemma mass : k*n^2 ≤ m^2 := by
  let s := univ.biUnion (fun i => (P.box i).points)
  have hs : s.card ≤ m^2 := by simpa [sq] using card_le_univ s
  dsimp only [s] at hs
  rw [card_biUnion (fun i _ j _ h => P.disj i j h)] at hs
  simpa [SquareBlock.count] using hs

end Pool
end Debye.Grid
