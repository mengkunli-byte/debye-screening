import DBPressureTile
import DBPressureLight

/-! A pressure defect negligible compared with area along one discrete
ray in the activity parameter, without interchanging thermodynamic
and ultraviolet limits. -/
open MeasureTheory Filter Topology Set Finset
noncomputable section
namespace Debye.Press
open Grid Energy Marks Angular

variable {d z ε : ℝ} {q Q : Square} {r : ℕ} {w : Weight}

def dilate (q : Square) {r : ℕ} (hr : 0 < r) : Square :=
  ⟨q.center,(r:ℝ)*q.radius,mul_pos (by positivity) q.pos⟩

lemma forward_mass (hr : 0 < r) (hR : Q.radius = (r:ℝ)*q.radius) (w : Weight) :
    (∫ x in Q.inside,(pull Q.center q.center (r:ℝ)⁻¹ (by positivity) w x).re) =
      (r:ℝ)^2 * ∫ x in q.inside,(w x).re := by
  have hr' : 0 < (r:ℝ) := by positivity
  rw [zoom_integral q.center Q.center hr' (inside_meas q) (inside_meas Q)
    (zoom_inside hr' hR)]
  simp only [smul_eq_mul,pull,zoom_round _ _ hr']

namespace Atlas
variable (A : Atlas d)

lemma down (hz : 0 < z) (ho : Outer q Q) (hw : Positive w)
    (h : ∀ x,x ∉ q.inside → w x = 0) :
    first (A.M z .D Q) w ≤ first (A.M z .D q) w := by
  rw [first_eq,first_eq]
  exact (A.ok z).order_D A.hd A.hd1 hz ho _ _ (fun _ => hw) (fun _ => h)

lemma antitone (hz : 0 < z) (ho : Outer q Q) (hw : Positive w)
    (h : ∀ x,x ∉ q.inside → w x = 0) :
    A.gap Q z w ≤ A.gap q z w := by
  refine sub_le_sub (A.down hz ho hw h) ?_
  rw [first_eq,first_eq]
  exact (A.ok z).order_N A.hd A.hd1 hz ho _ _ (fun _ => hw) (fun _ => h)

lemma light_tiled (q : Square) (hz : 0 < z) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℕ} {Q : Square}, Q.radius = (r:ℝ)*q.radius →
      ∀ w : Weight, Positive w → (∀ x,(w x).re ≤ 2) →
      first (A.M z .D Q) w ≤ (r:ℝ)^2*ε + C*(∫ x in Q.inside,(w x).re) := by
  obtain ⟨C,hC,h⟩ := A.light q z he
  refine ⟨C,hC,?_⟩
  intro n T hR w hw hu
  let S (i : Site n) := tile q T i
  let f (i : Site n) := piece (S i) w
  have hl (i : Site n) :
      first (A.M z .D T) (f i) ≤ ε + C*(∫ x in (S i).inside, (w x).re) := by
    have hq : (S i).radius = q.radius := rfl
    apply (A.down hz (tile_out hR i) (piece_pos _ hw) (piece_out _ w)).trans
    rw [A.translate hq (by decide)]
    have hi : (∫ x in (S i).inside,(w x).re) =
        ∫ x in q.inside, (pull q.center (S i).center 1 one_pos (f i) x).re := by
      have ha := zoom_inside (q:=q) (Q:=S i) one_pos (by simpa)
      rw [zoom_integral q.center (S i).center one_pos (inside_meas q) (inside_meas _) ha,
        one_pow,one_smul]
      refine setIntegral_congr_fun (inside_meas q) fun x hx => ?_
      exact congrArg Complex.re (piece_in _ _ _ ((ha x).2 hx)).symm
    rw [hi]
    refine h _ (fun _ => piece_pos (S i) hw _) ?_
    intro x
    change (piece (S i) w (zoom _ _ _ x)).re ≤ 2
    by_cases h' : zoom q.center (S i).center 1 x ∈ (S i).inside
    · rw [piece_in _ _ _ h']; exact hu _
    · rw [piece_out _ _ _ h',Complex.zero_re]; norm_num
  have heq := first_linear (A.ok z .D T) A.hd A.hd1 w (fun _ : Site n => 1) f
    (by simpa only [Complex.ofReal_one,one_mul] using assemble hR w)
  simp only [one_mul] at heq
  rw [heq]
  apply (sum_le_sum (s:=univ) (fun i _ => hl i)).trans_eq
  rw [sum_add_distrib,←mul_sum,sum_mass hR w,sum_const,card_univ,nsmul_eq_mul]
  simp [Site,sq,mul_assoc]

lemma area_bound (q : Square) (hz : 0 < z) :
    ∃ B : ℝ, ∀ {r : ℕ} {Q : Square}, Q.radius = (r:ℝ)*q.radius →
      A.F .N Q z ≤ B*(r:ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := A.light_tiled q hz one_pos
  refine ⟨1+C*(edge q)^2*2,?_⟩
  intro n T hR
  have hw := Drive.win T
  have hu : ∀x,(T.window x).re ≤ 2 := by
    intro x
    by_cases hx : x ∈ T.inside <;> norm_num [Square.window,hx]
  apply (sub_nonneg.mp (A.gap_nonneg T hw hz)).trans
  apply (h hR T.window hw hu).trans
  apply (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (weight_mass T hw hu) hC.le)).trans_eq
  rw [edge,edge,hR];ring

theorem surface (q : Square) (hz : 0 < z) (he : 0 < ε) :
    ∃ K : ℝ, ∀ r : ℕ, 0 < r →
      A.G q (z*(r:ℝ)^(2-d)) ≤ K + z * ε * (r:ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := A.light_tiled q hz (half_pos he)
  obtain ⟨K,w,⟨hw,hu,hm⟩,hK⟩ := A.small_loss q (show 0 < ε/(2*C) by positivity)
  refine ⟨K,fun r hr => ?_⟩
  have hR : (dilate q hr).radius = (r:ℝ)*q.radius := rfl
  apply (hK _).trans
  rw [mul_assoc z,← A.push hr hR (b:=.D) (by decide)]
  apply add_le_add le_rfl
  rw [mul_assoc z]
  apply mul_le_mul_of_nonneg_left _ hz.le
  apply (h hR (pull (dilate q hr).center q.center (r:ℝ)⁻¹ (by positivity) w) (fun _ => hw _) (fun _ => hu _)).trans
  rw [forward_mass hr hR w]
  apply (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm (sq_nonneg _)) hC.le)).trans_eq
  field_simp
  ring

end Atlas
end Debye.Press
