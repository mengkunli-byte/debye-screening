import DBDetector

/-!
# Passing to square averages from the unnormalised susceptibility

For mesh 1/N and coarse side s, take L=(sN)^2 and C=χN^2. Only
C/L≤1/4 is used. There is no bound on a point field independent of N.
-/
noncomputable section
open Finset MeasureTheory
namespace Debye.Cross
variable {Ω ι : Type*} [MeasurableSpace Ω] [Preorder Ω]
    {μ : Measure Ω} {C T : ℝ} {n L : ℕ}
    {U : Ω → ι → ℝ} {J : Cell → Finset ι}

def avg (J : Cell → Finset ι) (L : ℕ) (u : ι → ℝ) (x : Cell) :=
   (∑ i ∈ J x, u i) / (L:ℝ)

structure Chi (μ : Measure Ω) (U : Ω → ι → ℝ) (C : ℝ) : Prop where
  measurable : ∀ i, Measurable (fun ω => U ω i)
  mono : ∀ i, Monotone (fun ω => U ω i)
  lp : ∀ i, MemLp (fun ω => U ω i) 2 μ
  bound : ∀ I : Finset ι, (∫ ω, (∑ i ∈ I, U ω i)^2 ∂μ) ≤ C*I.card

structure Tile (n L : ℕ) (J : Cell → Finset ι) : Prop where
  pos : 0 < L
  size : ∀ x ∈ square n, (J x).card = L
  separate : (square n : Set Cell).PairwiseDisjoint J

lemma Chi.block (h : Chi μ U C) (I : Finset ι) (hL : 0 < L) :
    (∫ ω, ((∑ i ∈ I, U ω i)/(L:ℝ))^2 ∂μ) ≤ C*I.card/(L:ℝ)^2 := by
  simp_rw [div_pow]
  rw [integral_div]
  exact div_le_div_of_nonneg_right (h.bound I) (by positivity)

lemma Chi.block_sum (h : Chi μ U C) (ht : Tile n L J) :
    (∫ ω, (∑ x ∈ square n, avg J L (U ω) x)^2 ∂μ) ≤ C/L*mass n := by
  classical
  let I := (square n).biUnion J
  have hi : I.card = (square n).card*L := by
    rw [show I=(square n).biUnion J from rfl,card_biUnion ht.separate]
    rw [sum_congr rfl ht.size,sum_const, smul_eq_mul]
  have hh (ω) : (∑ x ∈ square n, avg J L (U ω) x) = (∑ i ∈ I, U ω i)/(L:ℝ) := by
    simp only [avg,I,sum_biUnion ht.separate,sum_div]
  simp_rw [hh]
  apply (h.block I ht.pos).trans
  rw [hi,mass,Nat.cast_mul]
  have hL : (0:ℝ) < L := by exact_mod_cast ht.pos
  apply le_of_eq
  field_simp

variable [IsProbabilityMeasure μ]

/-- Wrong-integer exclusion from χ and sparse quotient tests. -/
theorem tile_plateau (h : Chi μ U C) (ht : Tile n L J)
    (hχ : C/L ≤ 1/4) (ha : PosAssoc μ) {p : ℝ} {B : Ω → Finset Cell}
    {K : Ω → Cell → ℤ} (hp : Sparse μ B p) (hr : Rate p)
    (hn : 0 < n) (hE : ∀ ω, B ω ⊆ square n)
    (hc : ∀ ω, Calibrated n (B ω) T (avg J L (U ω)) (K ω)) (hT : 1 ≤ 2*T)
    {A : Set Ω} {x : Cell} {D : ℝ} (hw : ∀ ω ∈ A, Passage n (B ω) (K ω) x D) :
    μ.real A ≤ Real.exp (-D) + Real.exp (-(n:ℝ)/8) + 16*(C/L)/mass n := by
  refine plateau_from_chi ha hp hr hn hE hc hT ?_ ?_ ?_ ?_ (h.block_sum ht) hw
  · intro x _
    exact (Finset.measurable_sum (J x) fun i _ => h.measurable i).div_const _
  · intro x _
    have hl := (memLp_finsetSum (J x) (fun i _ => h.lp i)).const_mul ((L:ℝ)⁻¹)
    simpa only [avg,div_eq_inv_mul] using hl
  · intro x _ ω ξ hω
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => h.mono i hω) (by positivity)
  · intro x hx
    simp only [avg,← sq]
    apply (h.block _ ht.pos).trans
    rw [ht.size x hx]
    have hL : (0:ℝ) < L := by exact_mod_cast ht.pos
    exact le_trans (le_of_eq (show C*L/(L:ℝ)^2 = C/L by field_simp)) hχ

end Debye.Cross
