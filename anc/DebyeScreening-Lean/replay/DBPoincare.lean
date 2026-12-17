import DBSquare

/-! The Neumann subtraction and the Dirichlet trace give the same
dimensionally sharp bound. The constants are not optimized. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.Energy

variable (q : Square)

lemma inside_meas : MeasurableSet q.inside :=
  (isOpen_lt (by fun_prop) continuous_const : IsOpen q.inside).measurableSet

lemma area_mass : (area q).real univ = edge q ^ 2 := by
  rw [area,Measure.real,Measure.restrict_apply_univ]
  exact region_mass q

lemma lp_offset (u : Test) (m : ℝ) : MemLp (fun x => u.1 x - m) 2 (area q) :=
  (test_lp q.inside u).sub (memLp_const m)

lemma mean_shift (u : Test) (a : ℝ) :
    (edge q)^2 * (a - ⨍ y in q.inside,u.1 y)^2 ≤ ∫ y in q.inside, (a-u.1 y)^2 := by
  have hm : MemLp (fun y => a-u.1 y) 2 (area q) :=
    (memLp_const a).sub (test_lp q.inside u)
  have h := cs_one hm
  have hq := edge_pos q
  rw [area_mass,integral_sub (integrable_const _) u.integrable.integrableOn,
    integral_const,smul_eq_mul,area_mass] at h
  rw [setAverage_eq,region_mass,smul_eq_mul]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hq)
  refine le_trans ?_ h
  apply le_of_eq
  have := q.pos
  field_simp

lemma point_neumann (u : Test) {x : Plane} (hx : x ∈ q.inside) :
    (u.1 x - ⨍ y in q.inside,u.1 y)^2 ≤
      2 * edge q * horizontal q u x.2 + 2 * ∫ y in q.inside,((u.dir Test.e₂).1 y)^2 := by
  have h₁ : MemLp (fun y => u.1 x-u.1 y) 2 (area q) :=
    (memLp_const _).sub (test_lp q.inside u)
  have h₂ := (integral_vertical q u).1.const_mul (2*edge q)
  have hb := (mean_shift q u (u.1 x)).trans
    (setIntegral_mono_on (f:=fun y => (u.1 x-u.1 y)^2)
      (g:=fun y => 2*edge q*horizontal q u x.2+2*edge q*vertical q u y.1)
      h₁.integrable_sq ((integrable_const _).add h₂) (inside_meas q)
      (fun _ hy => difference q u hx hy))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (edge_pos q))
  refine hb.trans (le_of_eq ?_)
  rw [integral_add (integrable_const _) h₂,integral_const,smul_eq_mul,integral_const_mul,
    area_mass q,(integral_vertical q u).2]
  ring

lemma point_dirichlet (u : Test) (hu : tsupport u.1 ⊆ q.inside)
    {x : Plane} (hx : x ∈ q.inside) :
    (u.1 x)^2 ≤ 2 * edge q * horizontal q u x.2 +
      2 * ∫ y in q.inside,((u.dir Test.e₂).1 y)^2 := by
  rw [rectangle] at hu hx
  have hz : u.1 (q.center.1-q.radius,x.2) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => lt_irrefl _ (hu h).1.1
  have ha : q.center.1-q.radius ∈ Icc (q.center.1-q.radius) (q.center.1+q.radius) :=
    ⟨le_rfl,by linarith [q.pos]⟩
  have h := along₁ u x.2 ha (Ioo_subset_Icc_self hx.1)
  rw [hz,sub_zero,show q.center.1+q.radius-(q.center.1-q.radius)=edge q by unfold edge;ring] at h
  change (u.1 x)^2 ≤ edge q * horizontal q u x.2 at h
  have hv : 0 ≤ ∫ y in q.inside,((u.dir Test.e₂).1 y)^2 :=
    integral_nonneg fun _ => sq_nonneg _
  linarith [sq_nonneg (u.1 x)]

lemma point {b : Wall} (u : Trial b q) {x : Plane} (hx : x ∈ q.inside) :
    (centerProbe b q u.1 x)^2 ≤ 2 * edge q * horizontal q u.1 x.2 +
      2 * ∫ y in q.inside,((u.1.dir Test.e₂).1 y)^2 := by
  unfold centerProbe
  split
  · next h => exact point_dirichlet q u.1 (u.2 h) hx
  · exact point_neumann q _ hx

def total (u : Test) (x : Plane) :=
  ((u.dir Test.e₁).1 x)^2 + ((u.dir Test.e₂).1 x)^2

lemma total_int (u : Test) (U : Set Plane) : IntegrableOn (total u) U :=
  (test_lp U (u.dir Test.e₁)).integrable_sq.add (test_lp U (u.dir Test.e₂)).integrable_sq

lemma total_pos (u : Test) (x : Plane) : 0 ≤ total u x := add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma center_lp (b : Wall) (u : Test) : MemLp (centerProbe b q u) 2 (area q) := by
  rw [center_eq]
  exact lp_offset q _ _

theorem poincare {b : Wall} (u : Trial b q) :
    (∫ y in q.inside, (centerProbe b q u.1 y)^2) ≤
      2 * (edge q)^2 * ∫ y in q.inside,total u.1 y := by
  have h₁ := (integral_horizontal q u.1).1.const_mul (2*edge q)
  refine (setIntegral_mono_on (f:=fun y => (centerProbe b q u.1 y)^2)
    (g:=fun y => 2*edge q*horizontal q u.1 y.2+2*∫ x in q.inside,((u.1.dir Test.e₂).1 x)^2)
    (center_lp q b _).integrable_sq (h₁.add (integrable_const _)) (inside_meas q)
    (fun _ hy => point q u hy)).trans (le_of_eq ?_)
  unfold total
  rw [integral_add h₁ (integrable_const _),integral_const,smul_eq_mul,integral_const_mul,
    area_mass q,(integral_horizontal q u.1).2,
    integral_add (test_lp q.inside (u.1.dir Test.e₁)).integrable_sq
      (test_lp q.inside (u.1.dir Test.e₂)).integrable_sq]
  ring

end Debye.Energy
