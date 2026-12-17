import DBRatioConditional

/-! Independent averaging of the two artificial patch radii. The radii
may be discrete; only the marginal load at each lattice site matters. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye
variable {ι R S : Type} [Fintype ι] [Fintype R] [Fintype S]
  {a b : ι → ℝ} {f g : (ι → ℝ) → ℝ}

omit [Fintype ι] in
lemma CoordLip.nonneg (h : CoordLip a f) (i : ι) : 0 ≤ a i := by
  have hh := h i (Pi.single i 1) 0 (by intro j hj; simp [hj])
  simpa using (abs_nonneg _).trans hh

lemma weighted_bound {u : ℝ} {p : R → ℝ} {A : R → ι → ℝ}
    {c : ι → ℝ} (hp : 0 ≤ p) (hp1 : (∑ r,p r) = 1)
    (ht : ∀ r, u ≤ ∑ i, A r i * c i) :
    u ≤ ∑ i, (∑ r, p r * A r i) * c i := by
  calc
    u = ∑ r,p r * u := by rw [← Finset.sum_mul,hp1,one_mul]
    _ ≤ ∑ r,p r * ∑ i,A r i * c i :=
      sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (ht r) (hp r)
    _ = _ := by
      simp only [mul_sum, sum_mul, mul_assoc]
      exact sum_comm

lemma average_pair {u : ℝ} {p : R → ℝ} {q : S → ℝ}
    {A : R → ι → ℝ} {T : S → ι → ℝ} {c : ι → ι → ℝ}
    (hp : 0 ≤ p) (hp1 : (∑ r,p r) = 1)
    (hq : 0 ≤ q) (hq1 : (∑ s,q s) = 1)
    (ht : ∀ r s, u ≤ ∑ i, ∑ j, A r i * T s j * c i j) :
    u ≤ ∑ i, ∑ j, (∑ r,p r*A r i) * (∑ s,q s*T s j) * c i j := by
  have h1 (s : S) : u ≤ ∑ i, (∑ r,p r*A r i) * (∑ j,T s j*c i j) := by
    apply weighted_bound hp hp1
    intro r
    simpa only [mul_sum,mul_assoc] using ht r s
  have h2 : u ≤ ∑ j, (∑ s,q s*T s j) * ∑ i,(∑ r,p r*A r i) * c i j := by
    apply weighted_bound hq hq1
    intro s
    calc
      _ ≤ _ := h1 s
      _ = _ := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
  refine h2.trans_eq ?_
  conv_lhs => arg 2; ext j; rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

namespace RealBox
variable (B : RealBox ι)

/-- Finite-mesh input for two disjoint families of conditioning boxes.
No covariance or decay assertion is a field of this structure. -/
structure Shields (f g : (ι → ℝ) → ℝ) (a b : ι → ℝ) (M N : ℝ) where
  m : ℕ
  n : ℕ
  I : Fin m → ι → Prop
  J : Fin n → ι → Prop
  p : Fin m → ℝ
  q : Fin n → ℝ
  hp : 0 ≤ p
  hp1 : (∑ r,p r) = 1
  hq : 0 ≤ q
  hq1 : (∑ s,q s) = 1
  A : Fin m → ι → ℝ
  T : Fin n → ι → ℝ
  ho : ∀ r, outside (I r) g
  hsep : ∀ r s i, J s i → A r i = 0
  hA : ∀ r, CoordLip (A r) (B.patch (I r) f)
  hT : ∀ s, CoordLip (T s) (B.patch (J s) g)
  hleft : ∀ i, (∑ r,p r*A r i) ≤ M*a i
  hright : ∀ j, (∑ s,q s*T s j) ≤ N*b j

theorem shield_bound (h : B.Grounded) {M N : ℝ}
    (If : MemLp f 2 B.law) (Ig : MemLp g 2 B.law)
    (L : B.Shields f g a b M N) :
    |covar B.law f g| ≤ M*N*covar B.law (fieldSum a) (fieldSum b) := by
  have := B.prob h
  have h1 := average_pair (A:=L.A) (T:=L.T) (c:=fieldCov B.law)
    L.hp L.hp1 L.hq L.hq1 (fun r s => B.patch_bound (L.I r) (L.J s) h If Ig
        (L.ho r) (L.hsep r s) (L.hA r) (L.hT s))
  refine h1.trans ?_
  rw [fieldCov_sum (B.coord_L2 h),mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  have hL := sum_nonneg (s:=univ) fun r _ => mul_nonneg (L.hp r) ((L.hA r).nonneg i)
  have hR := sum_nonneg (s:=univ) fun s _ => mul_nonneg (L.hq s) ((L.hT s).nonneg j)
  have hC := (B.assoc h).fieldCov_nonneg (B.coord_L2 h) i j
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul (L.hleft i) (L.hright j) hR (hL.trans (L.hleft i))) hC).trans_eq (by ring)

end RealBox
end Debye
