import DBPoleShift

/-! Separation and energy additivity on a sufficiently fine mesh. -/
open MeasureTheory Finset Filter Topology Real
noncomputable section
namespace Debye.Grid
open Radial GreenCut
variable {q : Square} {k N : ℕ} {R : ℝ} {x : Fin k → Plane}
  {p : ∀ N, Fin k → Row q N}

lemma cutoff_separation {X Y : Plane} (A : GreenCut X R) (B : GreenCut Y R)
    (q : Square) (hs : 2*R < sep X Y) :
    ∀ᶠ N in atTop, ∀ i j : Row q N, sep (loc q N i) (loc q N j) ≤ 2*mesh N →
      A.χd q N i = 0 ∨ B.χd q N j = 0 := by
  have hε : 0 < (sep X Y-2*R)/2 := by linarith
  filter_upwards [mesh_zero.eventually (gt_mem_nhds hε)] with N h i j hij
  by_cases ht : R ≤ sep (loc q N i) X
  · exact Or.inl (A.base _ ht)
  right
  refine B.base (loc q N j) ?_
  have h' := sep_tri X (loc q N i) Y
  rw [sep_symm X (loc q N i)] at h'
  linarith [sep_tri (loc q N i) (loc q N j) Y]

lemma cutoff_form {X Y : Plane} (A : GreenCut X R) (B : GreenCut Y R)
    (q : Square) (hs : 2*R < sep X Y) :
    ∀ᶠ N in atTop, ∀ a b : Row q N, form (A.Td q N a) (B.Td q N b) = 0 := by
  filter_upwards [cutoff_separation A B q hs,eventually_gt_atTop 0] with N h hN a b
  have ha : 0 < mesh N := by unfold mesh; positivity
  have hr (i j : Row q N) (hn : sep (loc q N i) (loc q N j) ≤ 2*mesh N) :
      A.Td q N a i * B.Td q N b j = 0 := by
    rcases h i j hn with hh|hh <;> simp [Td,hh]
  refine sum_eq_zero fun e he => ?_
  have he' := sep_bond q.center ha (Or.inl ((mem_bonds e).mp he))
  have h₁ := hr e.1 e.2 he'
  have h₂ := hr e.2 e.1 (by rw [sep_symm]; exact he')
  have h₃ (i : Row q N) := hr i i (by simp [sep]; positivity)
  linarith only [h₁,h₂,h₃ e.1,h₃ e.2]

variable (C : ∀ i, GreenCut (x i) R)

lemma cutoff_eval (hs : distinct x R) (hp : ∀ i, tracks q (x i) (fun N => p N i)) :
    ∀ᶠ N in atTop, ∀ i j, (C i).Td q N (p N i) (p N j) =
      if i=j then Pot.drift-log (mesh N) else 0 := by
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  by_cases h : i=j
  · subst j
    filter_upwards [(C i).χd_top (hp i)] with N hn
    rw [ite_eq_left rfl,Td,Pi.mul_apply,hn,one_mul,kernelAt_diag]
  filter_upwards [cutoff_separation (C i) (C j) q (hs i j h),
    (C j).χd_top (hp j)] with N hn hj
  have he := hn (p N j) (p N j) (by simp [sep]; unfold mesh; positivity)
  rw [hj] at he
  rw [ite_eq_right h,Td,Pi.mul_apply,he.resolve_right one_ne_zero,zero_mul]

lemma drifted_energy_eq (d : ℝ) (b : Wall) (c : Fin k → ℝ)
    (hs : distinct x R) (hx : ∀ i, x i ∈ q.core R) (p : ∀ N, Fin k → Row q N) :
    ∀ᶠ N in atTop, (box (order q N) d 0 0 b).q (drifted C d (p N) c) =
      ∑ i, (2*d*c i)^2 * stiffness d *
         form ((C i).Td q N (p N i)) ((C i).Td q N (p N i)) := by
  have hv : ∀ᶠ N in atTop, ∀ i j, i ≠ j →
      form ((C i).Td q N (p N i)) ((C j).Td q N (p N j)) = 0 := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    by_cases h : i=j
    · simp [h]
    exact (cutoff_form (C i) (C j) q (hs i j h)).mono fun N hN _ => hN _ _
  filter_upwards [hv,eventually_all.mpr (fun i => (C i).Td_wall (hx i)
    (fun N => p N i))] with N hf hw
  rw [←RealBox.polar_diag,← RealBox.action_apply]
  simp only [drifted,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    RealBox.action_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [form_grid (hw i)]
    ring
  · intro j _ h
    rw [form_grid (hw j),hf j i h]
    ring

lemma drifted_energy (d : ℝ) (hd : 0 < d) (b : Wall) (c : Fin k → ℝ)
    (hs : distinct x R) (hx : ∀ i, x i ∈ q.core R)
    (hp : ∀ i, tracks q (x i) (fun N => p N i)) :
    Tendsto (fun N => (box (order q N) d 0 0 b).q (drifted C d (p N) c) -
      2*d*(∑ i,(c i)^2)*(Pot.drift-log (mesh N))) atTop
    (𝓝 (2*d*∑ i,(c i)^2*(C i).E)) := by
  have ht := tendsto_finsetSum univ (fun i _ =>
    ((C i).Td_energy (hx i) (hp i)).const_mul ((2*d*c i)^2*stiffness d))
  have hz (i) : (2*d*c i)^2*stiffness d * (2*π) = 2*d*(c i)^2 := by
    unfold stiffness
    field_simp
    ring
  have ht' : (∑ i, (2*d*c i)^2*stiffness d*(2*π*(C i).E)) =
      2*d*∑ i,(c i)^2*(C i).E := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [←mul_assoc,hz]; ring
  rw [ht'] at ht
  refine ht.congr' ?_
  filter_upwards [drifted_energy_eq C d b c hs hx p] with N hn
  rw [hn]
  simp only [sum_mul,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sub,←mul_assoc _ (2*π),hz]

end Debye.Grid
