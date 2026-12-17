import DBRatioPatchCost
/-! Affine supporting line for the conditional Gaussian insertion penalty.
No integrability of any unnormalised angle quotient is needed. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T H X Y : Finset ι} {B : RealBox ι}

open RealBox

def floorCost (B : RealBox ι) (I X : Finset ι) (C E : ℝ) :=
  toll B I X / C^2 * Real.exp (-E/2)

def AvgEnergy (B : RealBox ι) (I X : Finset ι) (E : ℝ) :=
  ∃ F : (ι → ℝ) → ℝ, Integrable F B.law ∧
    (∀ x, B.q (jump B I X x) ≤ F x) ∧ (∫ x,F x ∂B.law) ≤ E

variable {a : ι → ℝ} {C L E : ℝ}

lemma floor_pos (h : Admits B I) (X : Finset ι) (hC : 0 < C) (E : ℝ) :
    0 < floorCost B I X C E :=
  mul_pos (div_pos (toll_pos h X) (by positivity)) (Real.exp_pos _)

lemma floor_support (h : Admits B I) (hb : ∀ i,0 ≤ B.activity i) (hx : X ⊆ I)
    (hC : 0 < C)
    (ho : PhaseWindow a C L (oldZ B I)) (hn : PhaseWindow a C L (newZ B I X))
    (x : ι → ℝ) {u : ℝ} (hu : B.q (jump B I X x) ≤ u) (E : ℝ) :
    floorCost B I X C E * (1+(E-u)/2) ≤ offer B I X x := by
  have hv : 0 < oldZ B I x := wave_ext_pos h hb x
  have hw : 1 / C^2 ≤ newZ B I X x / oldZ B I x := by
    rw [div_le_div_iff₀ (by positivity) hv,one_mul]
    exact ((le_abs_self _).trans (ho.upper x)).trans
      ((le_mul_of_one_le_right hC.le (hn.lower x)).trans_eq (by ring))
  have he : Real.exp (-E/2) * (1+(E-u)/2) ≤ Real.exp (-B.q (jump B I X x)/2) := by
    rw [add_comm]
    apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hu]
  rw [floorCost,offer_exact h hb hx,mul_assoc]
  apply (mul_le_mul_of_nonneg_left he (div_nonneg (toll_pos h X).le (sq_nonneg _))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hw
    (mul_nonneg (toll_pos h X).le (Real.exp_pos _).le))
  exact le_of_eq (by ring)

lemma average_floor (hg : B.Grounded) (hb : ∀ i,0 ≤ B.activity i) (hx : X ⊆ I)
    (hC : 0 < C)
    (ho : PhaseWindow a C L (oldZ B I)) (hn : PhaseWindow a C L (newZ B I X))
    (hm : AvgEnergy B I X E) :
    floorCost B I X C E ≤ rat B univ X := by
  have h := admits_all hg I
  have := B.prob hg
  obtain ⟨F,hf,hf',hf''⟩ := hm
  have ho' : Integrable (offer B I X) B.law := by
    apply (integrable_const (μ:=B.law) (rat B I X)).mono'
      (borel_offer _ _ _).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    obtain ⟨hp,hb⟩ := h.offer_bounds hb hx x
    simpa only [Real.norm_eq_abs,abs_of_pos hp] using hb
  have he : Integrable (fun x => E-F x) B.law := (integrable_const (μ:=B.law) E).sub hf
  have he' := (integrable_const (μ:=B.law) (1:ℝ)).add (he.div_const 2)
  have ht := integral_mono (he'.const_mul (floorCost B I X C E)) ho'
    (fun x => floor_support h hb hx hC ho hn x (hf' x) E)
  simp only [Pi.add_apply,integral_const_mul,integral_add
    (integrable_const _) (he.div_const 2),integral_div,integral_sub
    (integrable_const _) hf,integral_const,probReal_univ,one_smul,
    offer_mean hg hb hx] at ht
  exact le_trans (le_mul_of_one_le_right (floor_pos h X hC E).le
    (show 1 ≤ 1+(E-(∫ x,F x ∂B.law))/2 by linarith)) ht

end Debye.Pins
