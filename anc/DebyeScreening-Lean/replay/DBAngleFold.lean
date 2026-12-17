import DBRiskGeneral
import DBFreePatch
open Finset MeasureTheory
noncomputable section
namespace Debye.Grid

lemma angle_support : ∀ᵐ x ∂angleLaw, x ∈ Set.Icc 0 (2*Real.pi) := by
  apply Measure.ae_smul_measure
  exact (ae_restrict_mem measurableSet_Ioc).mono (fun _ h => Set.Ioc_subset_Icc_self h)

lemma anglePair_int {f : ℝ × ℝ → ℝ} (h : Continuous f) :
    Integrable f (angleLaw.prod angleLaw) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (h.continuousOn (s:=Set.Icc 0 (2*Real.pi) ×ˢ Set.Icc 0 (2*Real.pi)))
  refine (integrable_const C).mono' h.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae angle_support,
    Measure.quasiMeasurePreserving_snd.ae angle_support]
    with z hp hq using hC z ⟨hp,hq⟩

lemma angleDouble {f : ℝ → ℝ} (hc : Continuous f)
    (h : Function.Periodic f (2*Real.pi)) :
    (∫ t, f (2*t) ∂angleLaw) = ∫ t, f t ∂angleLaw := by
  let p := 2*Real.pi
  have hp : 0 ≤ p := by unfold p; positivity
  rw [angleLaw,integral_smul_measure,integral_smul_measure]
  congr 1
  rw [←intervalIntegral.integral_of_le hp,←intervalIntegral.integral_of_le hp,
    intervalIntegral.integral_comp_mul_left f (by norm_num : (2:ℝ) ≠ 0),
    mul_zero,two_mul,← intervalIntegral.integral_add_adjacent_intervals
       (hc.intervalIntegrable 0 p) (hc.intervalIntegrable p (p+p))]
  have hh := h.intervalIntegral_add_eq p 0
  rw [zero_add] at hh
  rw [hh,smul_eq_mul]
  unfold p
  ring

lemma angleFold {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (pf : Function.Periodic f (2*Real.pi)) (pg : Function.Periodic g (2*Real.pi)) :
    (∫ y, f y ∂angleLaw) * (∫ y, g y ∂angleLaw) =
      ∫ z : ℝ × ℝ, f (z.1 + z.2) * g (z.1 - z.2) ∂angleLaw.prod angleLaw := by
  have e (u : ℝ) : (∫ v, f (u+v)*g (u-v) ∂angleLaw) =
      ∫ v, f (2*u+v)*g (-v) ∂angleLaw := by
    have p : Function.Periodic (fun v => f (u+v)*g (u-v)) (2*Real.pi) := by
      intro v
      dsimp
      rw [←add_assoc,pf,←sub_sub,pg.sub_eq]
    rw [← rotate_integral p u]
    simp [show ∀ v:ℝ, u+(v+u) = 2*u+v from fun v => by ring]
  rw [integral_prod _ (anglePair_int (by fun_prop))]
  simp only [e]
  rw [←integral_prod (fun z : ℝ × ℝ => f (2*z.1+z.2)*g (-z.2))
      (anglePair_int (by fun_prop)),integral_prod_symm _ (anglePair_int (by fun_prop))]
  have h (v : ℝ) : (∫ u, f (2*u+v)*g (-v) ∂angleLaw) =
      (∫ y, f y ∂angleLaw) * g (-v) := by
    have p : Function.Periodic (fun u => f (u+v)) (2*Real.pi) := by
      intro u
      dsimp
      rw [add_right_comm u,pf]
    rw [integral_mul_const, angleDouble (f:=fun u => f (u+v)) (by fun_prop) p,
      rotate_integral pf]
  simp only [h]
  rw [integral_const_mul]
  congr 1
  rw [angleLaw, integral_smul_measure, integral_smul_measure]
  congr 1
  rw [←intervalIntegral.integral_of_le (show (0:ℝ) ≤ 2*Real.pi by positivity),
    ←intervalIntegral.integral_of_le (show (0:ℝ) ≤ 2*Real.pi by positivity),
    intervalIntegral.integral_comp_neg]
  simpa [add_comm (2*Real.pi)] using pg.intervalIntegral_add_eq 0 (-(2*Real.pi))

theorem kernel_fold {X : Type} (K : X × ℝ → X × ℝ → ℝ)
    (hc : ∀ u v, Continuous (fun z : ℝ × ℝ => K (u,z.1) (v,z.2)))
    (hk : KernelPSD K) :
    KernelPSD (fun u v => ∫ z : ℝ × ℝ, K (u,z.1) (v,z.2) ∂angleLaw.prod angleLaw) := by
  intro n x b
  let G : ℝ → ℝ → ℝ := fun u v => ∑ i, ∑ j, b i * b j * K (x i,u) (x j,v)
  have hg : KernelPSD G := by
    intro m y c
    let e := Fintype.equivFin (Fin m × Fin n)
    have hp := hk _ (fun i => (x (e.symm i).2, y (e.symm i).1))
      (fun i => c (e.symm i).1 * b (e.symm i).2)
    have aux (F : Fin (Fintype.card (Fin m × Fin n)) → ℝ) :
        (∑ i, F i) = ∑ i : Fin m, ∑ j : Fin n, F (e (i,j)) := by
      rw [← Fintype.sum_prod_type (fun p => F (e p)),e.sum_comp]
    simp only [aux, Equiv.symm_apply_apply] at hp
    convert hp using 1
    apply sum_congr rfl
    intro i _
    simp only [G,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hgc : Continuous (Function.uncurry G) := by
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (hc (x i) (x j))
  have hp := hg.integral angleLaw hgc.measurable (anglePair_int hgc)
  have hi (i j : Fin n) := (anglePair_int (hc (x i) (x j))).const_mul (b i*b j)
  change 0 ≤ ∫ z : ℝ × ℝ, ∑ i, ∑ j, b i * b j * K (x i,z.1) (x j,z.2)
    ∂angleLaw.prod angleLaw at hp
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)] at hp
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), integral_const_mul] at hp
  exact hp

end Debye.Grid

