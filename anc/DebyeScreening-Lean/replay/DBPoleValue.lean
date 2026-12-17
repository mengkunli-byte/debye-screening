import DBPoleSum
import DBPoleIntegral

/-! The Neumann subtraction uses the exact mean of the discrete field;
the Haar angle does not enter the centered variational score. -/
open MeasureTheory Finset Filter Topology Real
noncomputable section
namespace Debye.Grid
open Radial GreenCut
variable {q : Square} {k N : ℕ} {R : ℝ} {x : Fin k → Plane}
  {p : ∀ N, Fin k → Row q N}

def tax (b : Wall) (q : Square) (N : ℕ) (f : Test) (c : Fin k → ℝ) :=
  if b=.D then 0 else (∑ i,testArray q N f i)+∑ i,c i

lemma price_charged (b : Wall) (f : Test) (p : Fin k → Row q N) (c : Fin k → ℝ)
    (u : Heights (order q N)) :
    price b (charged q N f p c) u =
      mesh N ^2 * (∑ i, u i * f.1 (loc q N i)) - tax b q N f c * averageH u +
      ∑ i, c i*u (p i) := by
  rw [charged_read,price_read]
  by_cases h : b=.D
  · simp only [centerAt,tax,ite_eq_left h,zero_mul,sub_zero,testArray,mul_sum,loc]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  simp only [centerAt,tax,ite_eq_right h,centered,mul_sub,sum_sub_distrib,←sum_mul,add_mul]
  have he : ∑ i, testArray q N f i * u i = mesh N ^2 * ∑ i, u i * f.1 (loc q N i) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by unfold testArray loc; ring
  rw [he]
  ring

lemma tax_limit (b : Wall) (q : Square) (f : Test) (c : Fin k → ℝ) :
    Tendsto (fun N => tax b q N f c / (mesh N ^ 2 * ∑ _ : Row q N,(1:ℝ))) atTop
      (𝓝 (GreenCut.avg b q f c)) := by
  by_cases h : b=.D
  · simp [h,tax,GreenCut.avg]
  have hq : 0 < volume.real q.inside := by
    rw [Energy.region_mass]; exact sq_pos_of_pos (Energy.edge_pos q)
  have ha := scalar_sum q (f:=fun _ => (1:ℝ)) continuous_const
  rw [setIntegral_const,smul_eq_mul,mul_one] at ha
  simp only [tax,GreenCut.avg,ite_eq_right h,testArray,←mul_sum]
  exact ((scalar_sum q f.diff.continuous).add_const _).div ha hq.ne'

lemma net_limit {y : Plane} (B : GreenCut y R) (b : Wall) (f : Test)
    (c : Fin k → ℝ) {w : ∀N, Row q N} (hw : tracks q y w) (hy : y ∈ q.core R) :
    Tendsto (fun N => mesh N ^2 * (∑ i, B.Td q N (w N) i * f.1 (loc q N i)) -
      tax b q N f c * averageH (B.Td q N (w N))) atTop
      (𝓝 (∫ z, B.T 0 z * (f.1 z - GreenCut.avg b q f c))) := by
  have hi : Integrable (B.T 0) := by simpa using B.T_integrable (continuous_const (y:=(1:ℝ)))
  simp only [mul_sub]
  rw [integral_sub (B.T_integrable f.diff.continuous) (hi.mul_const _),integral_mul_const,mul_comm _ (GreenCut.avg b q f c)]
  have h := (tax_limit b q f c).mul (B.Td_integral hy hw (continuous_const (y:=(1:ℝ))))
  simp only [mul_one] at h
  refine ((B.Td_integral hy hw f.diff.continuous).sub h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  have hm : mesh N ^ 2 ≠ 0 := by unfold mesh; positivity
  simp only [mul_one,averageH,sum_const,card_univ,nsmul_eq_mul]
  rw [div_mul_eq_mul_div,←mul_assoc,mul_comm (tax _ _ _ _ _) _,mul_assoc,
    mul_div_mul_left _ _ hm]
  ring

variable (C : ∀ i, GreenCut (x i) R)

lemma charge_poles (b : Wall) (f : Test) (c : Fin k → ℝ)
    (hs : distinct x R) (hp : ∀ i, tracks q (x i) (fun N => p N i)) :
    ∀ᶠ N in atTop, ∀ i,
      price b (charged q N f (p N) c) ((C i).Td q N (p N i)) =
      mesh N ^2 * (∑ j, (C i).Td q N (p N i) j * f.1 (loc q N j)) -
      tax b q N f c * averageH ((C i).Td q N (p N i)) +
      c i*(Pot.drift-log (mesh N)) := by
  filter_upwards [cutoff_eval C hs hp] with N hn i
  rw [price_charged]
  simp [hn]

lemma drifted_value (d : ℝ) (b : Wall) (f : Test) (c : Fin k → ℝ)
    (hs : distinct x R) (hx : ∀ i, x i ∈ q.core R)
    (hp : ∀ i, tracks q (x i) (fun N => p N i)) :
    Tendsto (fun N => price b (charged q N f (p N) c) (drifted C d (p N) c) -
        2*d*(∑ i,(c i)^2)*(Pot.drift-log (mesh N))) atTop
      (𝓝 (2*d*(∑ i, c i*(∫ y,(C i).T 0 y*(f.1 y-GreenCut.avg b q f c))))) := by
  have ht := (tendsto_finsetSum univ fun i _ =>
    (net_limit (C i) b f c (hp i) (hx i)).const_mul (c i)).const_mul (2*d)
  refine ht.congr' ?_
  filter_upwards [charge_poles C b f c hs hp] with N hn
  simp only [drifted,map_sum,map_smul,smul_eq_mul,hn,mul_sum,sum_mul,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

end Debye.Grid
