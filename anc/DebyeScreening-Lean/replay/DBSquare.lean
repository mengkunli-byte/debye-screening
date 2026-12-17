import DBOneAxis
import DBEvaluate

/-! Quantitative Poincaré on the actual square with no boundary regularity assumptions. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.Energy

abbrev interval (q : Square) (x : ℝ) := Ioo (x-q.radius) (x+q.radius)
abbrev edge (q : Square) := 2*q.radius
abbrev line (q : Square) (x : ℝ) := (volume : Measure ℝ).restrict (interval q x)
abbrev area (q : Square) := (volume : Measure Plane).restrict q.inside

lemma edge_pos (q : Square) : 0 < edge q := mul_pos two_pos q.pos

lemma rectangle (q : Square) :
    q.inside = interval q q.center.1 ×ˢ interval q q.center.2 := by
  ext x
  simp only [Square.inside,mem_ofPred_eq,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,
    max_lt_iff,abs_lt,mem_prod,interval,mem_Ioo]
  constructor
  · rintro ⟨⟨_,_⟩,_,_⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨⟨_,_⟩,_,_⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

lemma region_prod (q : Square) :
    area q = (line q q.center.1).prod (line q q.center.2) := by
  rw [area,rectangle,Measure.volume_eq_prod ℝ ℝ,line,line,Measure.prod_restrict]

lemma region_mass (q : Square) : volume.real q.inside = edge q ^ 2 := by
  rw [rectangle,Measure.volume_eq_prod ℝ ℝ,measureReal_prod_prod,
    Real.volume_real_Ioo,Real.volume_real_Ioo,
    max_eq_left (by linarith [q.pos]),max_eq_left (by linarith [q.pos])]
  unfold edge
  ring

lemma line_mass (q : Square) (x : ℝ) : (line q x).real univ = edge q := by
  rw [line,Measure.real,Measure.restrict_apply_univ,← Measure.real,Real.volume_real_Ioo,
    max_eq_left (by linarith [q.pos])]
  unfold edge
  ring

instance (q : Square) : IsFiniteMeasure (area q) := by
  rw [region_prod]
  infer_instance

variable (q : Square)
def horizontal (u : Test) (y : ℝ) := ∫ x, ((u.dir Test.e₁).1 (x,y))^2 ∂line q q.center.1
def vertical (u : Test) (x : ℝ) := ∫ y, ((u.dir Test.e₂).1 (x,y))^2 ∂line q q.center.2

lemma integral_horizontal (u : Test) :
    Integrable (fun x => horizontal q u x.2) (area q) ∧
    (∫ x,horizontal q u x.2 ∂area q) = edge q * ∫ x in q.inside,((u.dir Test.e₁).1 x)^2 := by
  have h := (test_lp q.inside (u.dir Test.e₁)).integrable_sq
  change Integrable _ (area q) at h
  rw [region_prod] at h
  change _ ∧ _ = edge q * ∫ x,((u.dir Test.e₁).1 x)^2 ∂area q
  rw [region_prod]
  constructor
  · exact h.integral_prod_right.comp_snd _
  rw [integral_fun_snd, line_mass, integral_prod_symm _ h]
  rfl

lemma integral_vertical (u : Test) :
    Integrable (fun x => vertical q u x.1) (area q) ∧
    (∫ x,vertical q u x.1 ∂area q) = edge q * ∫ x in q.inside,((u.dir Test.e₂).1 x)^2 := by
  have h := (test_lp q.inside (u.dir Test.e₂)).integrable_sq
  change Integrable _ (area q) at h
  rw [region_prod] at h
  change _ ∧ _ = edge q * ∫ x,((u.dir Test.e₂).1 x)^2 ∂area q
  rw [region_prod]
  constructor
  · exact h.integral_prod_left.comp_fst _
  rw [integral_fun_fst,line_mass,integral_prod _ h]
  rfl

lemma difference (u : Test) {x y : Plane} (hx : x ∈ q.inside) (hy : y ∈ q.inside) :
    (u.1 x-u.1 y)^2 ≤ 2*edge q * horizontal q u x.2 + 2*edge q * vertical q u y.1 := by
  rw [rectangle] at hx hy
  have h := along₁ u x.2 (Ioo_subset_Icc_self hy.1) (Ioo_subset_Icc_self hx.1)
  have k := along₂ u y.1 (Ioo_subset_Icc_self hy.2) (Ioo_subset_Icc_self hx.2)
  rw [show q.center.1+q.radius-(q.center.1-q.radius) = edge q by unfold edge; ring] at h
  rw [show q.center.2+q.radius-(q.center.2-q.radius) = edge q by unfold edge; ring] at k
  change (u.1 x - u.1 (y.1,x.2))^2 ≤ edge q * horizontal q u x.2 at h
  change (u.1 (y.1,x.2)-u.1 y)^2 ≤ edge q * vertical q u y.1 at k
  nlinarith only [h,k,sq_nonneg (u.1 x - 2*u.1 (y.1,x.2) + u.1 y)]

end Debye.Energy
