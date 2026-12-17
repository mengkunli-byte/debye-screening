import DBCordMeet

/-!
## Four positive tests imply a mass bound for every escaping path

Only one of the four tests is needed for a given escaping path; its
choice is made after the mark is observed. The four-test event is
increasing in the radial field and in the set of open edges.
-/
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace Debye.Cross.Cordon
open RealBox Grid

variable {m N : ℕ} {b : Bool} {x y : Cell} {d : Dir} {t c : ℝ}
    {B : RealBox (Site m)} {ω : Mark (Site m)}

def patch (m : ℕ) (b : Bool) (N : ℕ) (x : Cell) :=
  (univ : Finset (Site m)).filter (fun i => localTo 6 x (project b N i))

def score (b : Bool) (N : ℕ) (x : Cell) (d : Dir) (ω : Mark (Site m)) :=
  ∑ i ∈ patch m b N x, ∑ j ∈ patch m b N x,
    max (ω.1 i) 0 * max (ω.1 j) 0 *
      hit {S | spans b N x d S i j} ω.2

def success (m : ℕ) (b : Bool) (N : ℕ) (x : Cell) (d : Dir) (t : ℝ) :=
  {ω : Mark (Site m) | t^2 ≤ score b N x d ω}

def guardAt (m : ℕ) (b : Bool) (N : ℕ) (x : Cell) (t : ℝ) :=
  ⋂ d, success m b N x d t

lemma success_meas : MeasurableSet (success m b N x d t) := by
  apply measurableSet_le measurable_const
  unfold score
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((((measurable_pi_apply i).comp measurable_fst).max measurable_const).mul
      (((measurable_pi_apply j).comp measurable_fst).max measurable_const)).mul
       ((measurable_of_countable _).comp measurable_snd)

lemma success_rising : Rising (success m b N x d t) := by
  intro ω ω' h hh
  change t^2 ≤ score b N x d ω at hh
  change t^2 ≤ score b N x d ω'
  apply hh.trans
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have ha : Rising {S | spans (m:=m) b N x d S i j} := fun _ _ hs hp => spans.mono hs hp
  exact mul_le_mul (mul_le_mul (max_le_max (h.1 i) le_rfl) (max_le_max (h.1 j) le_rfl)
    (le_max_right _ _) (le_max_right _ _)) (ha.mono h.2) (hit_pos _ _)
      (mul_nonneg (le_max_right _ _) (le_max_right _ _))

lemma guard_meas : MeasurableSet (guardAt m b N x t) :=
  MeasurableSet.iInter (fun _ => success_meas)

lemma guard_rising : Rising (guardAt m b N x t) := by
  intro u v h hu
  exact Set.mem_iInter.mpr (fun d => success_rising h (Set.mem_iInter.mp hu d))

lemma guard_lower (h : B.Grounded) (hc : 0 ≤ c)
    (hs : ∀ d, c ≤ B.absolute.real (success m b N x d t)) :
    c^4 ≤ B.absolute.real (guardAt m b N x t) := by
  have := B.absolute_prob h
  let s := success m b N x
  have ha (d e : Dir) :
      c*c ≤ B.absolute.real (s d t ∩ s e t) :=
    (mul_le_mul (hs d) (hs e) hc measureReal_nonneg).trans
      ((B.absolute_assoc h).events success_meas success_meas success_rising success_rising)
  have hb : guardAt m b N x t =
      (s (false,false) t ∩ s (false,true) t) ∩ (s (true,false) t ∩ s (true,true) t) := by
    ext ω
    rw [guardAt,Set.mem_iInter]
    exact ⟨fun f => ⟨⟨f _,f _⟩,⟨f _,f _⟩⟩,fun ⟨⟨a,b'⟩,⟨c',d⟩⟩
      ⟨u,v⟩ => by cases u <;> cases v <;> assumption⟩
  rw [hb,show c^4=c*c*(c*c) by ring]
  refine le_trans (mul_le_mul (ha (false,false) (false,true)) (ha (true,false) (true,true)) (by positivity) measureReal_nonneg) ?_
  exact (B.absolute_assoc h).events (success_meas.inter success_meas)
    (success_meas.inter success_meas) (success_rising.inter success_rising)
       (success_rising.inter success_rising)

def massAt {ι : Type} (J : Finset ι) (a : ι) (ω : Mark ι) :=
  ∑ i ∈ J, max (ω.1 i) 0 * hit {S | contact a i S} ω.2

lemma mass_pos {ι : Type} (J : Finset ι) (a : ι) (ω : Mark ι) :
    0 ≤ massAt J a ω :=
  sum_nonneg (fun _ _ => mul_nonneg (le_max_right _ _) (hit_pos _ _))

lemma score_le {a : Site m} (ha : ∀ i j, spans b N x d ω.2 i j →
      contact a i ω.2 ∧ contact a j ω.2) :
    score b N x d ω ≤ (massAt (patch m b N x) a ω)^2 := by
  rw [sq,massAt,sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  by_cases h : spans b N x d ω.2 i j
  · rw [hit_mem (show ω.2 ∈ {S | spans b N x d S i j} from h),
        hit_mem (show ω.2 ∈ {S | contact a i S} from (ha i j h).1),
        hit_mem (show ω.2 ∈ {S | contact a j S} from (ha i j h).2)]
    simp only [mul_one,le_refl]
  · rw [hit_out (show ω.2 ∉ {S | spans b N x d S i j} from h),mul_zero]
    exact mul_nonneg (mul_nonneg (le_max_right _ _) (hit_pos _ _))
      (mul_nonneg (le_max_right _ _) (hit_pos _ _))

lemma captured {a : Site m} (ha : Captures b N x ω.2 a) (ht : ω ∈ guardAt m b N x t) :
    t ≤ massAt (patch m b N x) a ω := by
  obtain ⟨d,hd⟩ := ha
  have hh : t^2 ≤ score b N x d ω := Set.mem_iInter.mp ht d
  nlinarith [mass_pos (patch m b N x) a ω,hh.trans (score_le hd)]

def account {ι : Type} (I J : Finset ι) (ω : Mark ι) :=
  ∑ i ∈ I, ∑ j ∈ J, observable i j ω

lemma account_pos {ι : Type} (I J : Finset ι) : 0 ≤ account I J :=
  fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (hit_pos _ _)

lemma mass_le {ι : Type} (I J : Finset ι) (a : ι) (ω : Mark ι) :
    massAt I a ω * massAt J a ω ≤ account I J ω := by
  rw [massAt,sum_mul]
  apply sum_le_sum
  intro i _
  rw [massAt,mul_sum]
  apply sum_le_sum
  intro j _
  unfold observable
  rw [mul_mul_mul_comm]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (le_max_right _ _) (le_max_right _ _))
  by_cases hi : contact a i ω.2
  · by_cases hj : contact a j ω.2
    · rw [hit_mem (show ω.2 ∈ {S | contact a i S} from hi),
          hit_mem (show ω.2 ∈ {S | contact a j S} from hj),
          hit_mem (show ω.2 ∈ {S | contact i j S} from along (back hi) hj),one_mul]
    · rw [hit_out (show ω.2 ∉ {S | contact a j S} from hj),mul_zero]
      exact hit_pos _ _
  · rw [hit_out (show ω.2 ∉ {S | contact a i S} from hi),zero_mul]
    exact hit_pos _ _

lemma bridge.charge (hc : bridge b N x y ω.2) (hN : 0 < N) (ht : 0 ≤ t)
    (hf : ¬localTo 4 x y) (hx : ω ∈ guardAt m b N x t) (hy : ω ∈ guardAt m b N y t) :
    t^2 ≤ account (patch m b N x) (patch m b N y) ω := by
  obtain ⟨a,ha,ha'⟩ := hc.paired hN hf
  rw [sq]
  exact (mul_le_mul (captured ha hx) (captured ha' hy) ht (mass_pos _ _ _)).trans
    (mass_le _ _ _ _)

end Debye.Cross.Cordon
