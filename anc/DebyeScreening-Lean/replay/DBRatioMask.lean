import DBRatioQuota
import DBRatioPinFactor
import DBRatioLive
/-! Literal slit law, retaining every unpinned cosine with its own phase. -/

open MeasureTheory Finset Real
noncomputable section
namespace Debye.Slits
open Grid Shell Onsager Pins
variable {n m k : ℕ} {A d t M q a g c : ℝ} {b : Wall}
  {I J H : Finset (Site n)} {P : SquareBlock n m} {L : Finset (Fin m)}


def mask (P : SquareBlock n m) (B : RealBox (Site n)) (J : Finset (Site n))
    (i : Site m) := if P.put i ∈ J then B.activity (P.put i) else 0

def marked (α θ : Heights m) (i : Site m) := (α i:ℂ) * phase (θ i)

lemma mark_read (α θ x : Heights m) :
    raw (marked α θ) x = ∑ i,α i * Real.cos (θ i+x i) := by
  simp only [raw,wave,marked,mul_assoc,←phase_add,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp only [phase,mul_comm Complex.I,Complex.exp_ofReal_mul_I_re]

lemma raw_restrict {B : RealBox (Site n)} (hj : J ⊆ P.points) (θ x : Heights n) :
    raw (marked (mask P B J) (P.projection θ)) (P.projection x) =
      Pins.inner B J (θ+wipe Jᶜ x) := by
  let g (i : Site n) := if i ∈ J then B.activity i * Real.cos ((θ+wipe Jᶜ x) i) else 0
  have hg : ∀ i,i∉P.points → g i=0 := fun i hi => by simp [g,show i∉J from fun h => hi (hj h)]
  have hr : (∑ i,g i) = Pins.inner B J (θ+wipe Jᶜ x) := by
    simp [g,Pins.inner]
  rw [mark_read,←hr,←P.restrict_sum _ hg]
  apply sum_congr rfl
  intro i _
  by_cases h : P.put i ∈ J <;>
    simp [mask,g,SquareBlock.projection,wipe,h]

lemma bare_ground (B : RealBox (Site n)) (J : Finset (Site n)) :
    (ground B J).bare = ground B.bare J := by
  simp [ground,extra,RealBox.bare]

theorem read_wave {B : RealBox (Site n)} (h : Admits B J) (hj : J ⊆ P.points)
    (θ : Heights n) :
    waveFactor B J θ = ∫ x, Real.exp (raw (marked (mask P B J) (P.projection θ)) x)
      ∂((ground B Jᶜ).bare.law.map P.projection) := by
  let F (x : Heights n) := Real.exp (Pins.inner B J (θ+x))
  have hp : Admits B.bare (Jᶜ)ᶜ := by rw [compl_compl]; exact h
  have := (ground B.bare Jᶜ).prob (ground_grounded _ _ hp)
  have hi : Integrable (fun x => F (wipe Jᶜ x)) (ground B.bare Jᶜ).law := by
    refine (integrable_const (Real.exp (∑ i∈J,|B.activity i|))).mono' ?_ (ae_of_all _ ?_)
    · have hc := wipe_cont Jᶜ
      apply Continuous.aestronglyMeasurable
      unfold F Pins.inner
      fun_prop
    intro x
    unfold F
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    apply sum_le_sum
    intro i _
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  rw [integral_map (proj_meas P).aemeasurable (raw_cont _).rexp.measurable.aestronglyMeasurable,
    bare_ground]
  simp only [raw_restrict hj]
  have hh := live_expect hp F hi
  rw [compl_compl] at hh
  exact hh.symm

end Debye.Slits
