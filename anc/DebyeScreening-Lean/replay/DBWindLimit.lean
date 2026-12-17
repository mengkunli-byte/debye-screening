import DBWindTransfer

/-! Auxiliary grounding is sent to zero in the ambient integral only. -/
open Filter Topology
open MeasureTheory Finset
noncomputable section
namespace Debye.Pins.Winding
open RealBox

variable {ι κ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ] {I J S : Finset ι}
  {A B : RealBox ι} (W : Winding ι κ S)


variable {r : ℝ} {F G : (ι → ℝ) → ℝ}

def surcharge (B : RealBox ι) (C : Finset ι) (r : ℝ) : RealBox ι :=
  {B with mass := fun i => B.mass i + if i ∈ C then r else 0}

lemma surcharge_le (B : RealBox ι) (C : Finset ι) (hr : 0 ≤ r) (x : ι → ℝ) :
    (surcharge B C r).weight x ≤ B.weight x := by
  rw [weight,weight,Real.exp_le_exp]
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine add_le_add_left (sum_le_sum fun i _ => ?_) _
  simp only [surcharge]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by split <;> positivity))
    (sq_nonneg _)

lemma mass_drop (h : B.Grounded) (ha : ∀ i,0 ≤ B.activity i)
    (C : Finset ι) (h' : (surcharge B C r).Grounded) (hr : 0 ≤ r) :
    W.mass (surcharge B C r) Sᶜ 0 ≤ W.mass B Sᶜ 0 :=
  integral_mono (W.weight_int h' ha disjoint_compl_left 0)
    (W.weight_int h ha disjoint_compl_left 0) (fun _ => surcharge_le B C hr _)

lemma drop_limit (h : B.Grounded) (hf : TestOn F S) (C : Finset ι) :
    Tendsto (fun t => ∫ x,(surcharge B C t).weight x * F x) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x,B.weight x * F x)) := by
  have hi : Integrable B.weight := by
    by_contra hn
    exact (B.Z_pos h).ne' (integral_undef hn)
  refine tendsto_integral_filter_of_dominated_convergence B.weight
    (Eventually.of_forall fun t => ((weight_cont _).measurable.mul hf.me).aestronglyMeasurable)
    ?_ hi ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ae_of_all _ fun x => by
      have hn : 0 ≤ (surcharge B C t).weight x := (Real.exp_pos _).le
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hn (hf.lo x))]
      exact (mul_le_of_le_one_right hn (hf.hi x)).trans
        (surcharge_le B C (le_of_lt (show 0<t from ht)) x)
  · refine ae_of_all _ fun x => ?_
    have he : Continuous (fun t => (surcharge B C t).weight x * F x) := by
      unfold weight q phaseSum
      simp only [surcharge]
      have hu i : Continuous (fun t:ℝ => if i ∈ C then t else 0) := by
        by_cases hi : i∈C <;> simp [hi] <;> fun_prop
      fun_prop
    simpa only [surcharge,ite_self,add_zero] using
      (he.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))

theorem compare (h : B.Grounded) (ha : ∀ i,0 ≤ B.activity i) (hd : Disjoint I S)
    {c : ℝ} (hc : 0 < c) (hl : W.Gap B (I ∪ S)ᶜ c)
    (hf : TestOn F S) (hg : TestOn G S) (he : W.chartEq F G)
    (hp : ∀ x k,F (x + W.offset k) = F x)
    (C : Finset ι) {L : ℝ} (hL : 0 ≤ L)
    (hs : ∀ r : ℝ,0 < r → r ≤ 1 → ∃ A, Restore A (surcharge B C r) ∧
      W.Spring A (r/2) ∧ (∫ x,A.weight x * G x) / fibre A Sᶜ 0 ≤ L) :
    (∫ x,F x ∂B.law) ≤
      (toll*theta c)^Fintype.card κ * rat B Iᶜ S * L := by
  rw [B.eval]
  have ht := toll_pos
  have hw : (∫ x,B.weight x * F x) ≤ toll^Fintype.card κ * W.mass B Sᶜ 0 * L := by
    apply le_of_tendsto (drop_limit h hf C)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht' ht''
    have hh : 0 < t := ht'
    have hh' : t ≤ 1 := ht''
    obtain ⟨A,h₁,h₂,h₃⟩ := hs t hh hh'
    refine (W.transfer h₁ h₂ (by positivity) (by linarith) hf hg he hp).trans ?_
    have hw := (W.pos h₁.top h₁.top_pos disjoint_compl_left 0).le
    exact (mul_le_mul_of_nonneg_left h₃ (mul_nonneg (by positivity) hw)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (W.mass_drop h ha C h₁.top hh.le) (by positivity)) hL)
  refine (div_le_div_of_nonneg_right hw (B.Z_pos h).le).trans ?_
  rw [mul_pow]
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (W.collar h ha hd hc hl) (show 0 ≤ toll^Fintype.card κ by positivity)) hL using 1 <;> ring

end Debye.Pins.Winding

