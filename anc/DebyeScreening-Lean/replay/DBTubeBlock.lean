import DBTubeFourth
import DBTubeMass
import DBSensorUniform
/-! Local moment bounds for a unit tile of a pinned tube, even with
positive lattice mass. No independence between tiles is required. -/
open MeasureTheory Finset Real
open scoped Classical
noncomputable section
namespace Debye.Tube
open Grid Onsager RealBox

variable {ι : Type} [Fintype ι] {B : RealBox ι} {I : ι → Prop}
  {N : ℕ} {e : Site N → Subtype I} {d q z : ℝ}

def Fits (B : RealBox ι) (I : ι → Prop) (d : ℝ) (e : Site N → Subtype I) : Prop :=
  ∀ v : Heights N, (∀ i, groundedEnds i ≠ 0 → v i = 0) →
    ∃ u : InPatch I, (∀ i,u (e i) = v i) ∧
      B.q (fill I u) ≤ (box N d 0 0 .D).q v + (mesh N)^2 * ∑ y,(v y)^2

def block (e : Site N → Subtype I) : InPatch I →ₗ[ℝ] Heights N where
  toFun u := fun i => u (e i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bare (h : B.Grounded) (hf : Fits B I d e) (hd : 0 < d) (hq : 0 < q)
    (hn : 0 < N) (bK : ℝ) :
    BareMajorant ((law B I).map (block e)) 0 (mesh N) d bK (walls q) (kernel q)
      (exp (bK/2)*Shell.baseCost d 1 (Shell.massiveMargin d)) (d/q) := by
  intro k s x
  let v := (2*d) • Shell.together s x
  obtain ⟨u,hu,he⟩ := hf v (fun i hi => by
    simp [v,Shell.value_wall s x hi])
  let a := arraySource 0 (mesh N) (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 s x
  let l := (source a).comp (block e)
  have hl (y : InPatch I) : l y = ∑ i, a i * block e y i := source_apply a (block e y)
  have hu' : block e u = v := funext hu
  have hh := var_lb B I h l u
  rw [hl,hu'] at hh
  have ht := Shell.massive_variational s x hn hd 0 (mesh N)
  have hv : 2*(d*Shell.lengthSum x - Shell.massiveMargin d*k) ≤ var B I l :=
    ht.trans ((sub_le_sub_left he _).trans hh)
  have hc : charArray ((law B I).map (block e)) a = (Real.exp (-(var B I l)/2):ℂ) := by
    rw [charArray,integral_map (block e).continuous_of_finiteDimensional.aemeasurable
      (show Continuous (fun y : Heights N => phase (∑i,a i*y i)) by
        unfold phase;fun_prop).aestronglyMeasurable]
    simp_rw [←hl]
    exact char B I h l
  rw [hc,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),amplitude,mul_pow,mul_pow,
    mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Shell.variance_to_arrows x hd hq (by unfold mesh;positivity) zero_lt_one
      (unit_scale hn).ge hv) (by positivity)

def pulse (e : Site N → Subtype I) (d bK z : ℝ) (u : InPatch I) :=
  ∑ i,act d z bK (mesh N) * Real.cos (u (e i))

def tileBound (d bK q z : ℝ) :=
  expBound (1 * (1:ℝ)^2 * (Real.exp (bK/2)*Shell.baseCost d 1 (Shell.massiveMargin d))
    * (rowCost q+1)^(d/q)) (d/q) (13*|z|+1)

theorem tile_exp (h : B.Grounded) (hf : Fits B I d e)
    (hd : 0 < d) (hdq : d < q) (hq : q < 1) (hn : 0 < N) (bK z : ℝ) :
    Integrable (fun u => Real.exp (13*|pulse e d bK z u|)) (law B I) ∧
    (∫ u,Real.exp (13*|pulse e d bK z u|) ∂law B I) ≤ tileBound d bK q z := by
  have hq0 := hd.trans hdq
  let H := Real.exp (bK/2)*Shell.baseCost d 1 (Shell.massiveMargin d)
  have hh : 0 ≤ H := by unfold H Shell.baseCost; positivity
  let Q : Square := ⟨0,1,zero_lt_one⟩
  let w := Q.window
  have hw (y : Plane) : ‖w y‖ ≤ 1 := by
    by_cases h : y ∈ Q.inside <;> simp [w, Square.window,h]
  have ha : 0 < mesh N := by unfold mesh; positivity
  have he := unit_scale hn
  have h0 := prob B I h
  have ha' := (block e).continuous_of_finiteDimensional.aemeasurable (μ:=law B I)
  have h1 := (Measure.isProbabilityMeasure_map_iff ha').2 h0
  have hm := sample_measurable (n:=N) 0 (mesh N) d bK
  have h2 := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 h1
  have hb := moments_bound (mesh_rows hq0.le hq hn) ha (area_site ha.le he.le)
    zero_le_one (sq_nonneg _) hh (div_nonneg hd.le hq0.le) ((div_lt_one hq0).mpr hdq).le
    (bare h hf hd hq0 hn bK) w hw
  have hz' := hb.exp (by have := rowCost_pos hq; positivity) ((div_lt_one hq0).mpr hdq)
    (show 0 < 13 * |z| + 1 by positivity)
  have hr (i : Site N) (y) (hy : y ∈ cell 0 (mesh N) i) : w y = 1 := by
    have hi : y ∈ Q.inside := by
      change ‖y-0‖ < 1
      apply (cell_near _ ha _ hy).trans_lt
      linarith
    simp [w, Square.window, hi]
  let g := fun x : Sample => Real.exp ((13*|z|+1) * ‖x.2 w‖)
  have hm' : Measurable g := (measurable_const.mul (absoluteMark_meas w)).exp
  have hg := (integrable_map_measure hm'.aestronglyMeasurable hm.aemeasurable).mp hz'.1
  have hi := (integrable_map_measure (hm'.comp hm).aestronglyMeasurable ha').mp hg
  have he' (u : InPatch I) : Real.exp (13*|pulse e d bK z u|) ≤
      g (sample 0 (mesh N) d bK (block e u)) := by
    change Real.exp (13 * |(box N d (coupling z d bK (mesh N)) 0 .D).phaseSum (block e u)|)
      ≤ Real.exp ((13*|z|+1) * ‖mark 0 (mesh N) d bK (block e u) w‖)
    rw [tilt_phase 0 ha d bK z 0 .D w hr,Real.exp_le_exp,abs_mul,←mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (Complex.abs_re_le_norm _)
      (abs_nonneg _) (by positivity)
  have hk : Integrable (fun u => Real.exp (13*|pulse e d bK z u|)) (law B I) :=
    hi.mono' (by apply Continuous.aestronglyMeasurable;unfold pulse;fun_prop) (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact he' u)
  refine ⟨hk,(integral_mono hk hi he').trans ?_⟩
  have ht := hz'.2
  change (∫ x,g x ∂_) ≤ _ at ht
  rw [integral_map hm.aemeasurable hm'.aestronglyMeasurable,
    integral_map ha' (f:=fun u => g (sample 0 (mesh N) d bK u)) (hm'.comp hm).aestronglyMeasurable] at ht
  exact ht
end Debye.Tube
