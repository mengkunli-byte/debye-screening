import DBPinSpin

/-! Smooth a crossing test and keep only the two end windows of a
hard-walled corridor. The cut definition of FK connectivity implies
that every contact from one end to the other contributes to the score. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Cross.Cordon
open Grid RealBox

variable {m N : ℕ} {b : Bool} {x : Cell} {d : Dir} {t : ℝ}
    {B : RealBox (Site m)} {S : Finset (Site m × Site m)}

def ramp (b : Bool) (N : ℕ) (x : Cell) (d : Dir) (t : ℝ)
    (ω : Mark (Site m)) :=
  min 1 (max 0 ((score b N x d ω - t^2)/t^2))

lemma score_meas : Measurable (score (m:=m) b N x d) := by
  unfold score
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((((measurable_pi_apply i).comp measurable_fst).max measurable_const).mul
      (((measurable_pi_apply j).comp measurable_fst).max measurable_const)).mul
       ((measurable_of_countable _).comp measurable_snd)

lemma score_mono : Monotone (score (m:=m) b N x d) := by
  intro ω ω' h
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have ha : Rising {S | spans (m:=m) b N x d S i j} := fun _ _ hs hp => spans.mono hs hp
  exact mul_le_mul (mul_le_mul (max_le_max (h.1 i) le_rfl) (max_le_max (h.1 j) le_rfl)
    (le_max_right _ _) (le_max_right _ _)) (ha.mono h.2) (hit_pos _ _)
      (mul_nonneg (le_max_right _ _) (le_max_right _ _))

lemma ramp_test : SoftTest (ramp (m:=m) b N x d t) := by
  refine ⟨measurable_const.min (measurable_const.max
    ((score_meas.sub measurable_const).div_const _)),?_,?_,?_⟩
  · exact fun _ => ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  · exact fun _ _ h => min_le_min le_rfl (max_le_max le_rfl
      (div_le_div_of_nonneg_right (sub_le_sub (score_mono h) le_rfl) (sq_nonneg _)))
  · intro S
    refine continuous_const.min (continuous_const.max ((Continuous.sub ?_ continuous_const).div_const _))
    unfold score
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact (((continuous_apply i).abs.max continuous_const).mul
       ((continuous_apply j).abs.max continuous_const)).mul (continuous_const
        (y:=hit {T | spans b N x d T i j} S))

lemma ramp_off {ω : Mark (Site m)} (h : ω ∉ success m b N x d t) :
    ramp b N x d t ω = 0 := by
  have hh : ¬ t^2 ≤ score b N x d ω := h
  rw [ramp,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_le.mp hh).le)
    (sq_nonneg _)),min_eq_right zero_le_one]

lemma ramp_on {ω : Mark (Site m)} (ht : 0 < t) (h : 2*t^2 ≤ score b N x d ω) :
    ramp b N x d t ω = 1 := by
  rw [ramp,min_eq_left]
  exact le_max_of_le_right ((le_div_iff₀ (by positivity : 0 < t^2)).mpr (by linarith))

lemma contact_steps {ι : Type} {S : Finset (ι × ι)} {i j : ι} (hc : contact i j S) :
    ∃ v : ℕ → ι, ∃ n, v 0 = i ∧ v n = j ∧ Chain S v n := by
  let a : ι → ℝ := fun k => if k=i then 1 else 0
  have hI : RealBox.Stable S (Reached S a) :=
    fun e he => ⟨fun h => h.more (Or.inl he),fun h => h.more (Or.inr he)⟩
  have hi : Reached S a i := ⟨fun _ => i,0,by simp [a],fun _ ht => by omega,rfl⟩
  obtain ⟨v,n,hv,ho,hj⟩ := hc _ hI hi
  exact ⟨v,n,by by_contra hn; exact hv (ite_eq_right hn),hj,ho⟩

structure Zone (m : ℕ) (b : Bool) (N : ℕ) (x : Cell) (d : Dir) where
  I : Site m → Prop
  U : Finset (Subtype I)
  V : Finset (Subtype I)
  row : ∀ i, I i → level d.2 (rotate d.1 x) (units d.1 b N i)
  first : ∀ i ∈ U, i.val ∈ patch m b N x ∧
    (units d.1 b N i.val).1 + 6 = (rotate d.1 x).1
  last : ∀ i ∈ V, i.val ∈ patch m b N x ∧
    (units d.1 b N i.val).1 = (rotate d.1 x).1 + 6

variable (Z : Zone m b N x d)

theorem Zone.contributes (he : B.bonds ⊆ Grid.bonds m)
    (hs : S ⊆ B.bonds) {u : InPatch Z.I} (hp : B.bondProb S (join Z.I u 0) ≠ 0)
    {i j : Subtype Z.I} (hi : i ∈ Z.U) (hj : j ∈ Z.V) (hc : contact i.val j.val S) :
    spans b N x d S i.val j.val := by
  have hk (e : Site m × Site m) (he : e ∈ S) :
      0 < (join Z.I u 0) e.1 * (join Z.I u 0) e.2 := by
    by_contra! hn
    apply hp
    unfold bondProb
    rw [prod_eq_zero he (show 1-Real.exp (B.shutLog (join Z.I u 0) e)=0 by
      simp [shutLog,abs_of_nonpos hn]),zero_mul]
  have ht : RealBox.Stable S Z.I := by
    intro e he
    have h := hk _ he
    by_cases h₁ : Z.I e.1 <;> by_cases h₂ : Z.I e.2 <;>
      simp [join_at,h₁,h₂] at *
  obtain ⟨v,n,hv,hv',hw⟩ := contact_steps hc
  exact ⟨v,n,hv,hv',hw,chain_walk (Subset.trans hs he) hw,
    (Z.first i hi).2,(Z.last j hj).2,
    fun k h => Z.row _ (hw.along ht (hv ▸ i.property) k h)⟩

end Debye.Cross.Cordon
