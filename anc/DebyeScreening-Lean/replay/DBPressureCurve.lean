import DBPressureLinear
import DBAngleDomains

/-! One family at every activity, synchronized by finite-law uniqueness.
A sharp tangent inequality only requires ordinary exponential moments. -/
open MeasureTheory Filter Topology Set Finset
noncomputable section
namespace Debye.Press
open Marks

structure Atlas (d : ℝ) where
  hd : 0 < d
  hd1 : d < 1
  M : ℝ → Family
  Z : ℝ → Partitions
  ok : ∀ z,finiteFamily d z (M z) (Z z)

variable {d z y δ : ℝ} {ν : Family} {Z : Partitions} {q : Square} {b : Wall}

lemma atlas_of (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1) :
    Nonempty (Atlas d) := by
  choose m hm _ using fun b q => (hf b q).raw
  exact ⟨⟨hd,hd1,fun t b q => (m b q).tilted (perturbVertex t (collar q).window),
    fun t b q => zfun (m b q) t (collar q).window,fun t b q =>
    (hm b q).activate ((hm b q).hasExp hd hd1) t⟩⟩

namespace Atlas
variable (A : Atlas d)
def L (b : Wall) (q : Square) (z : ℝ) := Real.log (A.Z z b q)
def F (b : Wall) (q : Square) (z : ℝ) := first (A.M z b q) q.window
def G (q : Square) (z : ℝ) := A.L .D q z - A.L .N q z
def gap (q : Square) (z : ℝ) (w : Weight) := first (A.M z .D q) w - first (A.M z .N q) w

lemma zpos (z : ℝ) (b : Wall) (q : Square) : 0 < A.Z z b q := (A.ok z b q).normalized.1

lemma prob (z : ℝ) (b : Wall) (q : Square) : IsProbabilityMeasure (A.M z b q) :=
  (A.ok z b q).normalized.2

lemma has (z : ℝ) (b : Wall) (q : Square) : HasVertexExp (A.M z b q) :=
  (A.ok z b q).hasExp A.hd A.hd1

lemma zero (b : Wall) (q : Square) : A.Z 0 b q = 1 := by
  obtain ⟨_,h,_⟩ := (A.ok 0 b q).raw
  exact ((A.ok 0 b q).unique h).2

lemma bare (b : Wall) (q : Square) : FiniteLaw d 0 b q (A.M 0 b q) 1 := by
  rw [← A.zero b q]
  exact A.ok 0 b q

lemma tilt (z : ℝ) (b : Wall) (q : Square) :
    A.Z z b q = zfun (A.M 0 b q) z q.window ∧
    A.M z b q = (A.M 0 b q).tilted (perturbVertex z q.window) := by
  obtain ⟨ρ,hρ,_,hz,he⟩ := (A.ok z b q).raw
  obtain rfl := (hρ.unique (A.bare b q)).1.symm
  exact ⟨hz,he⟩

lemma plane (b : Wall) (q : Square) (z y : ℝ) (w : Weight) :
    y * first (A.M z b q) w - z*A.F b q z ≤
      Real.log (zfun (A.M 0 b q) y w) - A.L b q z := by
  have := A.prob 0 b q
  have := A.prob z b q
  have ha := A.has z b q
  let f := perturbVertex z q.window
  let g := perturbVertex y w
  have hp : 0 < zfun (A.M 0 b q) y w := integral_exp_pos ((A.has 0 b q).int_exp y w)
  have he : (∫ x, Real.exp ((g-f) x) ∂A.M z b q) = zfun (A.M 0 b q) y w / A.Z z b q := by
    rw [(A.tilt z b q).2,integral_exp_tilted,(A.tilt z b q).1]
    change (∫ x, Real.exp ((f+(g-f)) x) ∂A.M 0 b q) / _ = _
    rw [add_sub_cancel]
    rfl
  have hi : Integrable (fun x => Real.exp ((g-f) x)) (A.M z b q) := by
    by_contra hn
    exact (div_pos hp (A.zpos z b q)).ne' (he.symm.trans (integral_undef hn))
  have hf : Integrable f (A.M z b q) := (first_int ha q.window).const_mul z
  have hg : Integrable g (A.M z b q) := (first_int ha w).const_mul y
  have ht := Pressure.exp_integral_lower _ (hg.sub hf) hi le_rfl
  rw [he] at ht
  simp only [Pi.sub_apply, integral_sub hg hf] at ht
  rw [L,←Real.log_div hp.ne' (A.zpos z b q).ne',Real.le_log_iff_exp_le
    (div_pos hp (A.zpos z b q))]
  unfold g f perturbVertex at ht
  rw [integral_const_mul,integral_const_mul] at ht
  exact ht

lemma tangent (b : Wall) (q : Square) (z y : ℝ) :
    (y-z)*A.F b q z ≤ A.L b q y - A.L b q z := by
  have h := A.plane b q z y q.window
  rw [← (A.tilt y b q).1] at h
  rw [sub_mul]
  exact h

lemma monotone (b : Wall) (q : Square) : Monotone (A.F b q) := by
  intro x y h
  rcases h.eq_or_lt with rfl | h
  · rfl
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith only [A.tangent b q x y,A.tangent b q y x]

lemma gap_nonneg (q : Square) {w : Weight} (hw : Positive w) (hz : 0 < z) :
    0 ≤ A.gap q z w := by
  rw [gap,sub_nonneg,first_eq,first_eq]
  exact ((A.ok z).order_walls A.hd A.hd1 hz q .D _ _ (fun _ => hw)).1

theorem small_loss (q : Square) (hδ : 0 < δ) :
    ∃ (C : ℝ) (w : Weight), Small q w δ ∧ ∀ z : ℝ,
      A.G q z ≤ C + z * first (A.M z .D q) w := by
  obtain ⟨Ω,m,μ,X,V,hx,hv,he⟩ := Angular.expose (A.bare .D q)
  obtain ⟨Ψ,n,ν,Y,W,hy,hw,he'⟩ := Angular.expose (A.bare .N q)
  obtain ⟨p,w,v,hp,hs,hvw,h⟩ := minorize_raw A.hd A.hd1 hx hy hv hw hδ
  rw [←he,←he'] at h
  refine ⟨- Real.log p,w,hs,fun z => ?_⟩
  have h' := h z
  rw [←(A.tilt z .N q).1] at h'
  have := A.prob 0 .D q
  have hpos : 0 < zfun (A.M 0 .D q) z v := integral_exp_pos ((A.has 0 .D q).int_exp z v)
  have hm := Real.log_le_log (mul_pos hp hpos) h'
  rw [Real.log_mul hp.ne' hpos.ne'] at hm
  have heq : A.F .D q z = first (A.M z .D q) v + first (A.M z .D q) w := by
    have hu : ∀ᵐ y ∂Energy.area q, q.window y =
        ∑ i : Fin 2, ((1:ℝ):ℂ) * (![v,w] i) y := by
      exact ae_of_all _ fun y => by simp [Fin.sum_univ_two,hvw]
    simpa [F,Fin.sum_univ_two] using first_linear (A.ok z .D q) A.hd A.hd1 q.window
      (fun _ : Fin 2 => 1) ![v,w] hu
  have ht := A.plane .D q z z v
  rw [heq] at ht
  unfold G L
  unfold L at ht
  linarith only [ht,hm]

end Atlas
end Debye.Press
