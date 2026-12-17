import DBWallCost
import DBPoincare

/-! The smooth-trial lower bound for mesh dual variances on D and N boxes.
Only the mesh is taken to zero: the vessel and both tests remain fixed. -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.Grid

variable {q : Square} {b : Wall}

lemma average_pick (q : Square) (u : Test) :
    Tendsto (fun N => averageH (n:=order q N) (pick q.center (mesh N) u)) atTop
      (𝓝 (⨍ x in q.inside,u.1 x)) := by
  have hq : 0 < volume.real q.inside := by
    rw [Energy.region_mass]
    exact sq_pos_of_pos (Energy.edge_pos q)
  have h := scalar_sum q (f:=fun _ => (1:ℝ)) continuous_const
  simp only [setIntegral_const,smul_eq_mul,mul_one] at h
  rw [setAverage_eq,smul_eq_mul,← div_eq_inv_mul]
  refine ((scalar_sum q u.2.1.continuous).div h hq.ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  have hm : mesh N ^ 2 ≠ 0 := by unfold mesh; positivity
  simp only [averageH,pick,sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact mul_div_mul_left _ _ hm

theorem trial_reading (q : Square) (b : Wall) (f u : Test) :
    Tendsto (fun N => ∑ i,testArray q N f i *
      centerAt b (pick q.center (mesh N) u) i) atTop
        (𝓝 ((Probe.test f).read q (centerProbe b q u))) := by
  have hm := scalar_sum q (f:=fun x => f.1 x*u.1 x) (f.2.1.continuous.mul u.2.1.continuous)
  by_cases hb : b = .D
  · simp only [testArray,centerAt,centerProbe,hb,ite_true,Probe.read,mul_assoc,← mul_sum]
    exact hm
  · have hi := hm.sub ((scalar_sum q f.2.1.continuous).mul (average_pick q u))
    simp only [Probe.read,centerProbe,hb,ite_false,mul_sub]
    rw [integral_sub (f.int_mul _ u.2.1.continuous).integrableOn
      (f.integrable.integrableOn.mul_const _),integral_mul_const]
    refine hi.congr' (Eventually.of_forall fun N => ?_)
    simp only [testArray,centerAt,hb,ite_false,centered,pick,mul_sub,sum_sub_distrib,
      sum_mul,mul_sum,mul_assoc]

theorem smooth_lower {d : ℝ} {q : Square} {b : Wall}
    (hd : 0 < d) (hb : b ≠ .P) (f : Test) (u : Test) (hu : allowed b q u)
    {a : ℝ} (ha : a < 2*(Probe.test f).read q (centerProbe b q u) - energy d (energyRegion b q) u) :
    ∀ᶠ N in atTop, ∃ y ∈ scores b d (testArray q N f), a < y := by
  rw [energyRegion, ite_eq_right hb] at ha
  have h := ((trial_reading q b f u).const_mul 2).sub (forward_limit q d u)
  filter_upwards [h.eventually (lt_mem_nhds ha),pick_energy hd u hu] with N hN hE
  exact ⟨_,⟨pick q.center (mesh N) u,rfl⟩,lt_of_lt_of_le hN (sub_le_sub_left hE _)⟩

end Debye.Grid
#print axioms Debye.Grid.smooth_lower
