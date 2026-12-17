import DBPeak
import DBPoleEnergy

/-! Multiple subtractions of Green poles.  The error is uniform over the
full dual unit ball, for charges of either sign and the empty configuration. -/
open MeasureTheory Finset Filter Topology Real
noncomputable section
namespace Debye.Grid
open Radial GreenCut
variable {q : Square} {n k N : ℕ} {d R : ℝ} {b : Wall} {x : Fin k → Plane}

def charged (q : Square) (N : ℕ) (f : Test) (p : Fin k → Row q N) (c : Fin k → ℝ)
    : Heights (order q N) := fun j =>
  testArray q N f j + ∑ i, if p i = j then c i else 0

def drifted (C : ∀ i, GreenCut (x i) R) (d : ℝ) (p : Fin k → Row q N) (c : Fin k → ℝ)
    : Heights (order q N) :=
  ∑ i, (2*d*c i) • (C i).Td q N (p i)

lemma charged_read (b : Wall) (f : Test) (p : Fin k → Row q N) (c : Fin k → ℝ)
    (u : Heights (order q N)) :
    price b (charged q N f p c) u = price b (testArray q N f) u +
      ∑ i, c i * centerAt b u (p i) := by
  rw [price_read,price_read]
  simp only [charged,add_mul,sum_add_distrib,sum_mul]
  congr 1
  rw [sum_comm]
  simp [ite_mul]

variable (C : ∀ i, GreenCut (x i) R)

lemma drifted_read (b : Wall) (f : Test) (p : Fin k → Row q N) (c : Fin k → ℝ)
    (u : Heights (order q N)) :
    ((price b (charged q N f p c) - (box (order q N) d 0 0 b).action
      (drifted C d p c)) u - price b (testArray q N (smooth f C c)) u) =
      ∑ i, c i * (centerAt b u (p i) - 2*d * (box (order q N) d 0 0 b).polar
        ((C i).Td q N (p i)) u - ∑ j, testArray q N (C i).g j * centerAt b u j) := by
  have he : price b (testArray q N (smooth f C c)) u = price b (testArray q N f) u +
      ∑ i, c i * ∑ j, testArray q N (C i).g j * centerAt b u j := by
    rw [price_read,price_read]
    simp only [testArray,smooth,Test.plus,Radial.comb, mul_add,mul_sum,add_mul,
      sum_add_distrib,sum_mul]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [LinearMap.sub_apply,charged_read,he]
  simp only [drifted,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    RealBox.action_apply,smul_eq_mul,mul_sub,sum_sub_distrib]
  simp only [mul_assoc,mul_left_comm,mul_comm]
  ring

theorem drifted_limit {p : ∀ N, Fin k → Row q N} {c : Fin k → ℝ} {f : Test}
    {s₀ : ℝ} {s : ℕ → ℝ} (hd : 0 < d) (hb : b ≠ .P)
    (hx : ∀ i, x i ∈ q.core R) (hp : ∀ i, tracks q (x i) (fun N => p N i))
    (h₀ : IsLUB (Radial.variational b q d
       (fun u => (Probe.test (smooth f C c)).read q (centerProbe b q u))) s₀)
    (hN : ∀ N, IsLUB (scores b d (charged q N f (p N) c)) (s N)) :
    Tendsto (fun N => s N -
      (2 * price b (charged q N f (p N) c) (drifted C d (p N) c) -
        (box (order q N) d 0 0 b).q (drifted C d (p N) c))) atTop (𝓝 s₀) := by
  apply peak_limit hd hb h₀ (fun N => (price_lub.mpr (hN N)).shift _)
  intro ε hε
  let A := ∑ i, |c i|
  have hA : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
  let δ := ε/(1+A)
  have hδ : 0 < δ := by unfold δ; positivity
  have h : ∀ᶠ N in atTop, ∀ i, ∀ u : Heights (order q N),
      |centerAt b u (p N i) - 2*d*(box (order q N) d 0 0 b).polar ((C i).Td q N (p N i)) u -
       ∑ j, testArray q N (C i).g j * centerAt b u j| ≤
         δ * (1 + (box (order q N) d 0 0 b).q u) :=
    eventually_all.mpr fun i => (C i).Td_weak (hx i) (hp i) hd b hδ
  filter_upwards [h] with N h u
  rw [drifted_read]
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul]
  apply (sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (h i u) (abs_nonneg (c i)))).trans
  rw [← sum_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg zero_le_one (mesh_q_nonneg hd b u))
  change A*δ ≤ ε
  exact (mul_le_mul_of_nonneg_right (show A ≤ 1+A by linarith) hδ.le).trans_eq
    (mul_div_cancel₀ _ (by positivity : (1+A) ≠ 0))

end Debye.Grid
