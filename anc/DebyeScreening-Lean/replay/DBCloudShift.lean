import DBCloudVisits
open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
noncomputable section
namespace Debye.Recovery

variable {m J k : ℕ} {U V : Plane} {α e : ℝ}
   {X:Type} [MeasurableSpace X] [NormedAddCommGroup X] [NormedSpace ℝ X]
   [BorelSpace X] {μ:Measure X} [IsGaussian μ] {F:Plane → StrongDual ℝ X}

open scoped Classical
def upPhase (m:ℕ) (φ:Square (4*m) → ℂ) (z:Plane) : ℝ×ℝ :=
   if h:z ∈ cloud m then ((φ h.choose).im, (φ h.choose).re) else (0,0)

lemma up_cont (m:ℕ) : Continuous (upPhase m) := by
  apply continuous_pi
  intro z
  simp only [upPhase]
  split <;> fun_prop

omit [MeasurableSpace X] [BorelSpace X] in
lemma up_eq (f:X) (c:ℝ) : Set.EqOn
    (upPhase m fun i => atPhase (F (grid 1 _ i) f + c))
    (phases F f c) (cloud m) := by
  intro z h
  have h0 : grid 1 _ h.choose = z := h.choose_spec
  dsimp [upPhase]
  rw [dite_eq_left h,h0]
  simp only [atPhase, phases,Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_re]

def shiftedMean (F:Plane → StrongDual ℝ X) (k:ℕ) (U:Plane) (f:X) :=
  (∑i:Square k,F (grid 1 k i+U) f) / (k:ℝ)^2

def obs (F:Plane → StrongDual ℝ X) (m:ℕ) (f:X) (i:Square (4*m)) :=
   atPhase (F (grid 1 _ i) f - F 0 f)

omit [MeasurableSpace X] [BorelSpace X] in
lemma obs_cont : Continuous (obs F m) := by unfold obs atPhase; fun_prop

lemma obs_mem {Y:Type} [NormedAddCommGroup Y] [SecondCountableTopology Y] (P:(Square (4*m) → ℂ) → Y)
    (hp:Continuous P) : MemLp (fun f => P (obs F m f)) 2 μ := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:Square (4*m) → ℂ) 1).image hp).isBounded.exists_norm_le
  refine MemLp.of_bound ((hp.comp obs_cont).aestronglyMeasurable) C ?_
  refine Filter.Eventually.of_forall fun x => hC _ ⟨obs F m x,?_,rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  exact (Complex.norm_exp_ofReal_mul_I _).le

lemma shifted_mem : MemLp (shiftedMean F k U) 2 μ := by
  let L : StrongDual ℝ X := ((k:ℝ)^2)⁻¹ • ∑i:Square k,F (grid 1 k i+U)
  have h : shiftedMean F k U = ⇑L := by
    funext f
    simp [shiftedMean,L,div_eq_mul_inv,mul_comm]
  rw [h]; exact IsGaussian.memLp_dual μ L _ (by simp)

def travelConstant (α e:ℝ) := 48*pairConst α |e| 16 6400

lemma travel_nonneg (ha:0≤α) (ht:α<2) : 0≤travelConstant α e :=
  mul_nonneg (by norm_num)
    (pairConst_nonneg ha ht (abs_nonneg _) (by norm_num) (by norm_num))

lemma split_dist (hu:Aligned m J U) (hv:Aligned m J V) (hne:V≠U) :
    (2:ℝ)^J ≤ ‖V-U‖ := by
  have h : ∃a:Fin 2, U a ≠ V a := by
    by_contra! he
    exact hne (by ext a; exact (he a).symm)
  obtain ⟨a,h⟩ := h
  obtain ⟨u,hu,_⟩ := hu a
  obtain ⟨v,hv,_⟩ := hv a
  apply le_trans _ (PiLp.norm_apply_le (V-U) a)
  rw [PiLp.sub_apply,hv,hu,Real.norm_eq_abs,←mul_sub,abs_mul,
    abs_of_pos (by positivity : (0:ℝ)<2^J)]
  apply le_mul_of_one_le_right (by positivity)
  have hh : v≠u := by intro hvu; rw [hu,hv,hvu] at h; exact h rfl
  rw [le_abs]
  rcases lt_or_gt_of_ne hh with h'|h'
  · right; linarith [show (v:ℝ)+1≤u by exact_mod_cast h']
  · left; linarith [show (u:ℝ)+1≤v by exact_mod_cast h']

theorem LogCloud.shift (H:LogCloud μ F m α e) (ha:0≤α) (ht:α<2)
    (hj:0<J) (hk:0<k) (hkm:k≤m) (hu:Aligned m J U) (hv:Aligned m J V) :
    ∃ P : (Square (4*m) → ℂ) → ℝ, Continuous P ∧
      (∫ f, (P (obs F m f) - (shiftedMean F k V f - shiftedMean F k U f))^2 ∂μ) ≤
         travelConstant α e * ((m:ℝ)/k)^2 / J := by
  have hs := travel_nonneg (e:=e) ha ht
  by_cases hh : V=U
  · refine ⟨fun _=>0,continuous_const,?_⟩
    simp only [hh,sub_self,zero_pow (by norm_num : 2≠0),integral_zero]
    positivity
  obtain ⟨P,hp,hP,he⟩ := translated_square hk hj (by norm_num : (0:ℝ)<1) ha ht
    (by rw [mul_one]; exact split_dist hu hv hh) (cloud_visits hkm hu hv) H.1 H.2
  refine ⟨P ∘ upPhase m,hp.comp (up_cont _),?_⟩
  refine le_trans (le_of_eq ?_) ((he fun f => -F 0 f).trans ?_)
  · refine integral_congr_ae <| Filter.Eventually.of_forall fun f => ?_
    have hq : P (upPhase m (obs F m f)) = P (phases F f (-F 0 f)) := by
      apply hP
      unfold obs
      simp only [sub_eq_add_neg]
      exact up_eq f (-F 0 f)
    simp only [Function.comp_apply,hq]
    simp only [target,mix,uniformSquare, shiftedMean,←mul_sum, sum_sub_distrib]
    simp only [show ∀ a:Plane,a+U+(V-U)=a+V from by intro a; abel]
    ring
  · have hh : ‖V-U‖ ≤ 4*(m:ℝ) := by
      linarith [norm_sub_le V U,aligned_norm hu,aligned_norm hv]
    have he : 0≤pairConst α |e| (16/(k*1:ℝ)^2) 6400 :=
      pairConst_nonneg ha ht (abs_nonneg _) (by positivity) (by norm_num)
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2) he) (by norm_num : (0:ℝ)≤3)) ?_
    unfold travelConstant pairConst
    exact le_of_eq (by ring)

end Debye.Recovery
