import DBFreeReplica
open Finset MeasureTheory
noncomputable section
namespace Debye.Grid

variable {n : ℕ} {d : ℝ}
open RealBox

lemma realSensor_int (p : Site n) (hd : 0 < d) (a θ : Heights n) :
    Integrable (sensor a θ) (quotientBare p d) := by
  have := quotientBare_prob p hd
  refine (integrable_const (Real.exp (∑ i, |a i|))).mono'
    (show Continuous (sensor a θ) by unfold sensor; fun_prop).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (show 0 < sensor a θ x from Real.exp_pos _)]
  exact sensor_upper a θ x

lemma realSensor_periodic (a θ : Heights n) : periodic (sensor a θ) := by
  intro x t
  simp [sensor,readFree,add_right_comm _ (2*Real.pi),← add_assoc]

lemma free_L2 (p : Site n) (hd : 0 < d) (i : Site n) :
    MemLp (fun x => x i) 2 (quotientBare p d) := by
  have := (anchor p d).prob (anchored p d hd)
  have hc := (anchor p d).coord_L2 (anchored p d hd)
  have ht : MemLp (fun t => t) 2 angleLaw :=
    MemLp.of_bound (by fun_prop) (2*Real.pi) (angle_support.mono fun x hx => by
      rw [Real.norm_eq_abs,abs_of_nonneg hx.1]; exact hx.2)
  have hm : MemLp averageH 2 (anchor p d).law :=
    by unfold averageH; simp only [div_eq_mul_inv]; exact
      (memLp_finsetSum univ (fun j _ => hc j)).mul_const (Fintype.card (Site n):ℝ)⁻¹
  rw [quotientBare,memLp_map_measure_iff (continuous_apply i).aestronglyMeasurable read_cont.aemeasurable]
  exact (((hc i).sub hm).comp_fst angleLaw).add (ht.comp_snd _)

lemma realSensor_loss (p : Site n) (hd : 0 < d) (a θ u : Heights n) (m : ℝ)
    {L : ℝ → ℝ} (hL : Admissible L) :
    Integrable (fun x => sensor a θ x * L (fieldSum u x - m)) (quotientBare p d) := by
  have := quotientBare_prob p hd
  have hw := realSensor_int p hd a θ
  have hi := ((fieldSum_mem u (free_L2 p hd)).sub (memLp_const m)).integrable_sq
  refine hL.int hw (fun x => (Real.exp_pos _).le) (by unfold fieldSum; fun_prop) ?_
  refine (hi.const_mul (Real.exp (∑ i, |a i|))).mono' ?_ ?_
  · exact Continuous.aestronglyMeasurable (by unfold sensor fieldSum; fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (show 0 ≤ sensor a θ x
    from (Real.exp_pos _).le) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (sensor_upper a θ x) (sq_nonneg _)

lemma app_periodic (a θ u : Heights n) (m : ℝ)
    {L : ℝ → ℝ} (hp : Function.Periodic L ((∑ i, u i) * (2*Real.pi))) :
    periodic (fun x => sensor a θ x * L (fieldSum u x-m)) := by
  intro x t
  have he := realSensor_periodic a θ x t
  dsimp only at he ⊢
  rw [he]
  have hs : fieldSum u (readFree (x,t+2*Real.pi))-m =
      (fieldSum u (readFree (x,t))-m)+(∑ i,u i)*(2*Real.pi) := by
    simp only [fieldSum,readFree,mul_add,sum_add_distrib,←sum_mul]; ring
  rw [hs,hp]

theorem realSensor_psd (a θ : Heights n) (A : ℝ) (ha : 0 ≤ a) (ha' : ∀ i, a i ≤ A)
    (c : Heights n) :
    KernelPSD (fun u v => sensor a θ (c+u+v) * sensor (fun _ => A) 0 (u-v)) := by
  let B : RealBox (Site n) := {box n 1 A 0 .N with K := 0}
  have h := B.attenuation_psd a θ ha ha' c
  have he (x : Heights n) : B.q x = 0 := by
    simp [B,box,q]
  have ht (x : Heights n) : B.attenuation a θ x = sensor a θ x := by
    simp [attenuation,he,sensor]
  have hw (x : Heights n) : B.weight x = sensor (fun _ => A) 0 x := by
    simp [weight,he,sensor,phaseSum]; rfl
  simpa only [ht,hw] using h

theorem free_loss_cross (p : Site n) (hd : 0 < d) (A : ℝ)
    (a θ u : Heights n) (ha : 0 ≤ a) (ha' : ∀ i, a i ≤ A)
    (m : ℝ) {L : ℝ → ℝ} (hL : Admissible L) (hc : Continuous L)
    (hp : Function.Periodic L ((∑ i, u i) * (2*Real.pi))) :
    (∫ x, sensor a θ x ∂quotientBare p d) *
     (∫ x, sensor (fun _ => A) 0 x * L (fieldSum u x) ∂quotientBare p d) ≤
    (∫ x, sensor a θ x * L (fieldSum u x - m) ∂quotientBare p d) *
     (∫ x, sensor (fun _ => A) 0 x ∂quotientBare p d) := by
  have he := app_periodic (fun _ => A) 0 u 0 hp
  have hi := realSensor_loss p hd (fun _ => A) 0 u 0 hL
  simp only [sub_zero] at he hi
  refine free_cross hd (by unfold sensor fieldSum; fun_prop)
      (by unfold sensor; fun_prop) (by unfold sensor; fun_prop)
      (by unfold sensor fieldSum; fun_prop)
      (app_periodic _ _ _ m hp) (realSensor_periodic _ _) (realSensor_periodic _ _) he
      (realSensor_loss p hd _ _ _ _ hL) (realSensor_int p hd _ _)
      (realSensor_int p hd _ _) hi ?_
  intro c
  obtain ⟨f,hf⟩ := hL.rank
  let V := fun x => fieldSum u x + (fieldSum u c - m)/2
  have hk := (realSensor_psd a θ A ha ha' c).diag (fun x => f (V x))
  convert hk using 1
  funext v w
  have e1 : fieldSum u (c+v+w)-m = V v + V w := by
    simp only [V,fieldSum,Pi.add_apply,mul_add,sum_add_distrib]; ring
  have e2 : fieldSum u (v-w) = V v - V w := by
    simp only [V,fieldSum,Pi.sub_apply,mul_sub,sum_sub_distrib]; ring
  rw [e1,e2,← hf]
  ring

theorem free_loss (p : Site n) (hd : 0 < d) (A : ℝ)
    (a θ u : Heights n) (ha : 0 ≤ a) (ha' : ∀ i, a i ≤ A)
    (m : ℝ) {L : ℝ → ℝ} (hL : Admissible L) (hc : Continuous L)
    (hp : Function.Periodic L ((∑ i, u i) * (2*Real.pi))) :
    (∫ x, sensor a θ x ∂quotientBare p d) *
     (∫ x, L (fieldSum u x) ∂freeLaw p d A) ≤
    (∫ x, sensor a θ x * L (fieldSum u x - m) ∂quotientBare p d) := by
  have := quotientBare_prob p hd
  have he (x : Heights n) : Real.exp ((box n d A 0 .N).phaseSum x) =
        sensor (fun _ => A) 0 x := by simp [phaseSum,sensor,box]
  have hz : 0 < ∫ x, sensor (fun _ => A) 0 x ∂quotientBare p d :=
    integral_exp_pos (realSensor_int p hd (fun _ => A) 0)
  rw [freeLaw,integral_tilted]
  simp only [he,smul_eq_mul,div_mul_eq_mul_div]
  rw [integral_div,←mul_div_assoc,div_le_iff₀ hz]
  exact free_loss_cross p hd A a θ u ha ha' m hL hc hp

/-- Only the *average* charge is constrained for this comparison.
The assertion involves the actual finite Neumann law, not its lift. -/
theorem free_chord (p : Site n) (hd : 0 < d) (A : ℝ)
    (a θ u : Heights n) (ha : 0 ≤ a) (ha' : ∀ i, a i ≤ A)
    (m : ℝ) (hu : (∑ i, u i) = 1) :
    (∫ x, sensor a θ x ∂quotientBare p d) *
     (∫ x, 1 - Real.cos (fieldSum u x) ∂freeLaw p d A) ≤
    ∫ x, sensor a θ x * (1 - Real.cos (fieldSum u x - m)) ∂quotientBare p d := by
  apply free_loss p hd A a θ u ha ha' m angle_ok (by fun_prop)
  rw [hu,one_mul]
  intro x
  simp

theorem free_square (p : Site n) (hd : 0 < d) (A : ℝ)
    (a θ u : Heights n) (ha : 0 ≤ a) (ha' : ∀ i, a i ≤ A)
    (m : ℝ) (hu : (∑ i, u i) = 0) :
    (∫ x, sensor a θ x ∂quotientBare p d) *
     (∫ x, (fieldSum u x)^2 ∂freeLaw p d A) ≤
    ∫ x, sensor a θ x * (fieldSum u x - m)^2 ∂quotientBare p d := by
  apply free_loss p hd A a θ u ha ha' m square_ok (by fun_prop)
  rw [hu,zero_mul]
  intro x
  simp

end Debye.Grid

