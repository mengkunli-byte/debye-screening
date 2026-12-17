import DBPinPosterior

/-! Local susceptibility with just a single observed trace.  In
contrast with the spatial average, this estimate need not improve with
the number of observations. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid.Pool
open RealBox Shell Pins SquareBlock
variable {n k m l : ℕ} {d z bK C A : ℝ} (P : Pool m n k)

def marker (S : Finset (Site m)) : Heights m := fun i => if i ∈ S then 1 else 0

lemma marker_read (S : Finset (Site m)) (x : Heights m) :
    fieldSum (marker S) x = ∑ i ∈ S,x i := by
  simp only [marker,fieldSum,ite_mul,one_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter]

def signed (S : Finset (Site m)) : Heights m := marker S - (S.card:ℝ) • (whole m).vec

lemma signed_read (S : Finset (Site m)) (x : Heights m) :
    fieldSum (signed S) x = (∑ i∈S,x i) - S.card * fullMean x := by
  rw [signed,fieldSum_minus,marker_read,←whole_read]
  simp only [fieldSum,Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sum]

lemma signed_zero (S : Finset (Site m)) (hm : 0 < m) :
    (∑ i,signed S i) = 0 := by
  have h := signed_read S (fun _ => 1)
  simpa [fieldSum,fullMean,sq,hm.ne'] using h

lemma signed_norm (S : Finset (Site m)) (hm : 0 < m) :
    (∑ i,(signed S i)^2) ≤ (S.card:ℝ) := by
  have he : (∑ i, signed S i * (S.card * (whole m).vec i)) = 0 := by
    rw [whole_vec,←sum_mul,signed_zero S hm,zero_mul]
  have hw : (∑ i,(marker S i)^2) = S.card := by
    simp only [marker,ite_pow,zero_pow (by decide : (2:ℕ) ≠ 0),one_pow,←sum_filter,
      filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  rw [←hw,←sub_zero (∑ i,(marker S i)^2),←mul_zero (2:ℝ),←he,mul_sum,←sum_sub_distrib]
  apply sum_le_sum
  intro i _
  simp only [signed,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  nlinarith [sq_nonneg (S.card * (whole m).vec i)]

lemma shift_L2 (p : Site m) (hd : 0 < d) (ha : 0 ≤ rowAct d z bK n)
    (hc : 0 ≤ C) (h : SLoss d z bK C) (hn : 16 ≤ n) (i : Fin k) :
    Integrable (fun x => (P.shift i x)^2) (freeLaw p d (rowAct d z bK n)) ∧
    (∫ x,(P.shift i x)^2 ∂freeLaw p d (rowAct d z bK n)) ≤ 1+segmentPrice d C := by
  have := freeLaw_prob p hd (rowAct d z bK n)
  have hi := P.shift_moment p hd ha hc h hn i
  have he (x : Heights m) : (P.shift i x)^2 ≤ 1+(P.shift i x)^12 := by
    set u := P.shift i x
    rcases le_total (u^2) 1 with h'|h'
    · exact h'.trans (le_add_of_nonneg_right (by positivity))
    · have ht := pow_le_pow_right₀ h' (show 1 ≤ 6 by decide)
      rw [pow_one,←pow_mul] at ht
      norm_num at ht
      linarith
  have hj := (integrable_const (1:ℝ)).add hi.1
  have hu := hj.mono' ((P.shift_meas i).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact he x)
  refine ⟨hu,(integral_mono hu hj he).trans ?_⟩
  rw [integral_add' (integrable_const _) hi.1,integral_const]
  simpa using hi.2

def localPrice (d C : ℝ) := 162*C+2*81^2*(1+segmentPrice d C)

theorem old_trace (hd : 0 < d) (ha : 0 ≤ rowAct d z bK n)
    (hc : 0 ≤ C) (h : SLoss d z bK C) (hn : 16 ≤ n)
    (S H : Finset (Site m)) (hS : S.card ≤ 81*n^2) (i : Fin k) (hw : P.seen i ⊆ H) :
    (∫ x,(∑ j∈S,wipe H x j)^2 ∂(ground (Grid.box m d (rowAct d z bK n) 0 .N) H).law) ≤
      localPrice d C * (n:ℝ)^4 := by
  obtain ⟨p,hp⟩ := P.seen_ne i
  let μ := freeLaw p d (rowAct d z bK n)
  have h₁ := h hn P.side p _ (Or.inl (signed_zero S p.1.pos))
  simp only [signed_zero S p.1.pos,chargeLoss,ite_true] at h₁
  have hs : (S.card:ℝ) ≤ 81*(n:ℝ)^2 := by exact_mod_cast hS
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left ((signed_norm S p.1.pos).trans hs)
    (by positivity))
  have hi : Integrable (fun x => (fieldSum (signed S) x)^2) μ := by
    simpa only [fieldSum,mul_comm] using freeLaw_integrable p hd (rowAct d z bK n)
      (signed S) (signed_zero S p.1.pos)
  obtain ⟨ij,hj⟩ := P.shift_L2 p hd ha hc h hn i
  let g (x : Heights m) := S.card * P.read i x
  have hg : Measurable g := ((P.box i).probe_meas P.row).const_mul _
  have hu (x : Heights m) :
      (fieldSum (marker S) x - g x)^2 ≤ 2 * (fieldSum (signed S) x)^2 +
        2*S.card^2 * (P.shift i x)^2 := by
    rw [marker_read,signed_read,shift]
    unfold g
    nlinarith only [sq_nonneg (((∑ j∈S,x j) - S.card * fullMean x) +
       S.card * (P.read i x - fullMean x))]
  have ih := (hi.const_mul 2).add (ij.const_mul (2*(S.card:ℝ)^2))
  have hmi : Integrable (fun x => (fieldSum (marker S) x-g x)^2) μ := by
    have hm : Continuous (fieldSum (marker S)) := by unfold fieldSum;fun_prop
    refine ih.mono' ((hm.measurable.sub hg).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hu x
  have ho := period_mse p hd ha p (hw hp) (marker S) g hg
    (fun x y hxy => congrArg (fun z:ℝ => S.card * z) ((P.box i).probe_strip P.row x y (fun j hj => hxy _ (hw hj))))
    (by
      intro x a
      simp only [marker_read,g,read,probe_add,sum_add_distrib,sum_const,nsmul_eq_mul]
      ring) hmi
  have ho' := ho.trans (integral_mono hmi ih hu)
  simp only [marker_read] at ho'
  refine ho'.trans ?_
  rw [integral_add' (hi.const_mul _) (ij.const_mul _),integral_const_mul,integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ)≤2))
    (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 2*(S.card:ℝ)^2))).trans ?_
  refine le_trans (b:=2 * (C * (n:ℝ)^2 * (81*(n:ℝ)^2)) +
     2*(81*(n:ℝ)^2)^2 * (1+segmentPrice d C)) ?_ (by unfold localPrice;exact le_of_eq (by ring))
  have := segmentPrice_pos hd hc
  gcongr

end Debye.Grid.Pool
