import DBLogCharge

/-! The neutral full-plane variational problem at a common circle cutoff.
This theorem proves an actual least upper bound, including finiteness,
without any assumption on the existence of a Gaussian field. -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.Radial

variable {k : ℕ} {Q : Square} {x : Fin k → Plane} {a d : ℝ} {c : Fin k → ℝ}

lemma probe_energy (ha : 0 < a) (hx : ∀ i, x i ∈ Q.core a) (hz : ∑ i, c i = 0)
    (v : Test) :
    (2 * ∑ i, c i * (Probe.circle (x i) a).read Q (centerProbe .P Q v)) -
       energy d (energyRegion .P Q) v =
      2 * data x c a v - stiffness d * pair v.1 v.1 := by
  let m : ℝ := ⨍ u in Q.inside, v.1 u
  have he (i : Fin k) : (Probe.circle (x i) a).read Q (centerProbe .P Q v) =
      mean (x i) a v.1 - m := by
    rw [Probe.read,ite_eq_left ⟨ha,hx i⟩]
    change mean (x i) a (fun y => v.1 y - m) = _
    rw [avg_sub (x i) ha.le v.2.1.continuous continuous_const, avg_const]
  simp only [he,mul_sub,sum_sub_distrib,← sum_mul,hz,zero_mul,sub_zero]
  simp [energy,energyRegion,pair,dot,pow_two,data]

theorem plane_lub (ha : 0 < a) (hd : 0 < d) (hx : ∀ i, x i ∈ Q.core a)
    (hz : ∑ i, c i = 0) :
    IsLUB (gaussianEnergySet .P Q d (fun i => .circle (x i) a) c) (response x c a d) := by
  let F := potential x c d ha
  let K := stiffness d
  have hk : 0 < K := by unfold K stiffness; positivity
  have he : Tendsto (fun n => K * pair (F n).1 (F n).1) atTop (𝓝 (response x c a d)) :=
    potential_energy x c ha hd hz
  constructor
  · rintro _ ⟨v,_,rfl⟩
    rw [probe_energy ha hx hz v]
    have hw := ((potential_weak x c ha hd v).const_mul (2:ℝ)).sub
      (tendsto_const_nhds (x:=K*pair v.1 v.1))
    refine le_of_tendsto_of_tendsto' hw he ?_
    intro n
    change 2 * (K * pair (F n).1 v.1) - K * pair v.1 v.1 ≤ K * pair (F n).1 (F n).1
    linarith only [mul_le_mul_of_nonneg_left (pair_sq (F n) v) hk.le]
  · intro r hr
    have h := ((potential_data x c ha d hz).const_mul (2:ℝ)).sub he
    rw [show 2*response x c a d - response x c a d = response x c a d by ring] at h
    refine le_of_tendsto' h ?_
    intro n
    apply hr
    exact ⟨F n,by simp [allowed],(probe_energy ha hx hz (d:=d) (F n)).symm⟩

end Debye.Radial
#print axioms Debye.Radial.plane_lub
