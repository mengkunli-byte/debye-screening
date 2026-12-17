import DBGridFree

/-! # Lattice activities and genuine Gaussian tilting
The amplitude changes with the mesh, the Gibbs law is tilted relative to
the normalized Gaussian law, and the uniform-angle law is normalized once. -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.RealBox
variable {ι : Type*} [Fintype ι] (B : RealBox ι)

def bare : RealBox ι := {B with activity := fun _ => 0}

lemma weight_exp (x : ι → ℝ) :
    B.weight x = Real.exp (-B.q x/2 + B.phaseSum x) := by
  rw [weight]
  congr 1
  ring

lemma bare_weight (x : ι → ℝ) : B.bare.weight x = Real.exp (-B.q x/2) := by
  simp [weight_exp, bare, phaseSum, q]

lemma law_bare :
    B.bare.law = volume.tilted (fun x => -B.q x/2) := by
  rw [law, tilt, densityLaw, Measure.tilted]
  simp_rw [bare_weight]

lemma tilt_bare (h : B.Grounded) : B.bare.law.tilted B.phaseSum = B.law := by
  have hi : Integrable (fun x => Real.exp (-B.q x/2)) volume := by
    simp_rw [← bare_weight]
    exact B.bare.weight_int h
  rw [law_bare, tilted_tilted hi, law, tilt, densityLaw, Measure.tilted]
  simp_rw [Pi.add_apply, weight_exp]

theorem Z_ratio :
    (∫ x, Real.exp (B.phaseSum x) ∂B.bare.law) = B.Z / B.bare.Z := by
  rw [law_bare, integral_exp_tilted, Z, Z]
  simp_rw [Pi.add_apply, bare_weight, weight_exp]

theorem Z_ratio_pos (h : B.Grounded) :
    0 < ∫ x, Real.exp (B.phaseSum x) ∂B.bare.law := by
  rw [Z_ratio]
  exact div_pos (B.Z_pos h) (B.bare.Z_pos h)

theorem tilt_integrable (h : B.Grounded) :
    Integrable (fun x => Real.exp (B.phaseSum x)) B.bare.law := by
  by_contra hin
  exact (B.Z_ratio_pos h).ne' (integral_undef hin)

end Debye.RealBox

namespace Debye.Grid
variable {n : ℕ}

lemma centered_loc_bound {a : ℝ} (ha : 0 < a) (i : Fin n) :
    |((i.val : ℝ) + 1/2 - n/2)*a| ≤ (n/2 - 1/2) * a := by
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  rw [abs_mul, abs_of_pos ha]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr (by constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val])) ha.le

lemma cell_near (o : Plane) {a : ℝ} (ha : 0 < a) (i : Site n) {x : Plane}
    (hx : x ∈ cell o a i) : ‖x-o‖ ≤ (n:ℝ)/2*a := by
  obtain ⟨⟨xl,xu⟩,yl,yu⟩ := hx
  simp only [location] at xl xu yl yu
  rw [Prod.norm_def, max_le_iff, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_le, abs_le]
  have h₁ := abs_le.mp (centered_loc_bound ha i.1)
  have h₂ := abs_le.mp (centered_loc_bound ha i.2)
  constructor <;> constructor <;> linarith

lemma cell_subset (q : Square) {N : ℕ} (hN : 0 < N)
    (i : Site (order q N)) :
    cell q.center (1 / (N:ℝ)) i ⊆
      {x | ‖x - q.center‖ < q.radius + 1 / (N:ℝ)} := by
  intro x hx
  have hn : (0:ℝ) < N := by positivity
  apply (cell_near q.center (one_div_pos.mpr hn) i hx).trans_lt
  rw [← sub_lt_iff_lt_add, one_div, ← sub_one_mul]
  have h : (↑⌊q.radius * (N:ℝ)⌋₊ : ℝ) ≤ q.radius * N :=
    Nat.floor_le (mul_nonneg q.pos.le hn.le)
  rw [order, ← div_eq_mul_inv, div_lt_iff₀ hn]
  push_cast
  linarith

lemma cellMean_one (o : Plane) {a : ℝ} (ha : 0 < a) (w : Weight) (i : Site n)
    (hw : ∀ y ∈ cell o a i, w y = 1) : cellMean o a w i = (1:ℂ) := by
  have he : (∫ x in cell o a i, w x) = ∫ _x in cell o a i, (1:ℂ) :=
    setIntegral_congr_fun (measurable_cell o a i) hw
  rw [cellMean, he, setIntegral_const, cell_area o ha.le,
    inv_smul_smul₀ (sq_pos_of_pos ha).ne']

def coupling (z d bK a : ℝ) := z * a^2 * amplitude d bK a

lemma coupling_pow {a : ℝ} (ha : 0 < a) (z d bK : ℝ) :
    coupling z d bK a = z * Real.exp (bK/2) * a^(2-d) := by
  rw [coupling, amplitude, sub_eq_add_neg (2:ℝ) d, Real.rpow_add ha, Real.rpow_two]
  ring

theorem tilt_phase (o : Plane) {a : ℝ} (ha : 0 < a) (d bK z t : ℝ) (b : Wall)
    (w : Weight) (hw : ∀ i : Site n, ∀ y ∈ cell o a i, w y = 1) (x : Heights n) :
    (box n d (coupling z d bK a) t b).phaseSum x = z * (mark o a d bK x w).re := by
  rw [mark_eq_average o ha]
  simp_rw [fun i => cellMean_one o ha w i (hw i), one_mul]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum, phase, Complex.exp_re, Complex.I_re,
    Complex.I_im, Complex.mul_re, Complex.mul_im]
  simp [RealBox.phaseSum, box, coupling, mul_assoc, mul_sum]

theorem law_tilt (o : Plane) {a : ℝ} (ha : 0 < a) (d bK z t : ℝ) (b : Wall)
    (hd : 0 < d) (ht : 0 ≤ t) (hb : b = .D ∨ 0 < t) (w : Weight)
    (hw : ∀ i : Site n, ∀ y ∈ cell o a i, w y = 1) :
    (box n d 0 t b).law.tilted (fun x => z * (mark o a d bK x w).re) =
      (box n d (coupling z d bK a) t b).law := by
  rw [← funext (tilt_phase o ha d bK z t b w hw)]
  exact (box n d (coupling z d bK a) t b).tilt_bare
    (grounded n d (coupling z d bK a) t b hd ht hb)

end Debye.Grid

