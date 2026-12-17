import DBPressureZoom

/-! Integer and translation covariance on Borel marks, obtained on the
actual mesh and then on any continuum realization. -/
open MeasureTheory Filter Topology Set Finset
noncomputable section
namespace Debye.Press
open Grid

variable {r n N : ℕ} {a d : ℝ} {q Q : Square} {ν : Law}

lemma weight_ext {w v : Weight} (h : w.toFun = v.toFun) : w = v := by
  cases w; cases v; congr

def markAvg (ν : Law) (w : Weight) := ∫ a,a.2 w ∂ν

lemma avg_limit {ν' : ℕ → Law} (hl : Grid.MixedLimit atTop ν' ν) (w : Weight) :
    Tendsto (fun i => markAvg (ν' i) w) atTop (𝓝 (markAvg ν w)) := by
  simpa [charMixed,probeMix,vertexProd,signed,markAvg] using
    hl (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 (fun _ : Fin 1 => true) (fun _ => w)

lemma avg_eq [IsProbabilityMeasure ν] (he : HasVertexExp ν) (w : Weight) :
    first ν w = (markAvg ν w).re := by
  have hi : Integrable (fun x : Sample => x.2 w) ν := by
    have h := he.moment (fun _ : Fin 1 => true) (fun _ => w)
    unfold vertexProd at h
    simpa [signed] using h
  exact integral_re hi

lemma avg_map (μ : Measure (Heights n)) (o O : Plane) {t : ℝ}
    (ht : 0 < t) (ha : 0 < a) (d bK : ℝ) (w : Weight) :
    markAvg (μ.map (sample O (t*a) d bK)) w =
      t^(2-d) • markAvg (μ.map (sample o a d bK)) (pull o O t ht w) := by
  have hm (v : Weight) : Measurable (fun x : Sample => x.2 v) :=
    (measurable_pi_apply _).comp measurable_snd
  rw [markAvg,markAvg,integral_map (sample_measurable _ _ _ _).aemeasurable (hm _).aestronglyMeasurable,
    integral_map (sample_measurable _ _ _ _).aemeasurable (hm _).aestronglyMeasurable,←integral_smul]
  exact integral_congr_ae (ae_of_all _ fun x => zoom_mark o O ht ha d bK x w)

def net (b : Wall) (d z bK : ℝ) (q : Square) (N : ℕ) :=
  if b = .N then neumann d z bK q N else dirichlet d z bK q N

lemma net_eq (hr : 0 < r) (hR : Q.radius = (r:ℝ)*q.radius) (hN : 0 < N)
    (b : Wall) (z bK : ℝ) (w : Weight) :
    markAvg (net b d z bK Q N) w = (r:ℝ)^(2-d) •
      markAvg (net b d (z*(r:ℝ)^(2-d)) bK q (r*N)) (pull q.center Q.center r (by positivity) w) := by
  have ha : 0 < mesh (r*N) := by unfold mesh; positivity
  have ht : 0 < (r:ℝ) := by positivity
  have he : mesh N = r * mesh (r*N) := by
    simp only [mesh,Nat.cast_mul]
    field_simp
  have ho : ⌊Q.radius * (N:ℝ)⌋₊ = ⌊q.radius * ((r*N:ℕ):ℝ)⌋₊ := by
    rw [hR,Nat.cast_mul,mul_assoc,mul_left_comm]
  have hor : order Q N = order q (r*N) := by rw [order,order,ho]
  unfold net
  split
  · let pin (k : ℕ) := ((⟨0,by omega⟩,⟨0,by omega⟩) : Site (2*k+1))
    let F (k : ℕ) (o : Plane) (a t : ℝ) (u : Weight) :=
      markAvg ((freeLaw (pin k) d t).map (sample o a d bK)) u
    change F ⌊Q.radius * (N:ℝ)⌋₊ Q.center (mesh N) (act d z bK (mesh N)) w =
      _ • F ⌊q.radius * ((r*N:ℕ):ℝ)⌋₊ q.center (mesh (r*N)) (act d _ bK _) _
    rw [ho,he,act,activity_rescale ha ht]
    exact avg_map (n:=order q (r*N)) (freeLaw (seed q (r*N)) d (act d (z*(r:ℝ)^(2-d)) bK (mesh (r*N)))) q.center Q.center ht ha d bK w
  · unfold dirichlet
    rw [hor,he,act,activity_rescale ha ht]
    exact avg_map _ _ _ ht ha d bK w

namespace Atlas
variable (A : Atlas d)

lemma net_limit {b : Wall} (hb : b ≠ .P) (z : ℝ) (Q : Square) (w : Weight) :
    Tendsto (fun i => markAvg (net b d z (renorm d) Q i) w) atTop
      (𝓝 (markAvg (A.M z b Q) w)) := by
  cases b with
  | P => contradiction
  | N => exact avg_limit ((A.ok z).neumann_mesh A.hd A.hd1 Q).1 w
  | D => exact avg_limit ((A.ok z).dirichlet_mesh A.hd A.hd1 Q).1 w

theorem scale (hr : 0 < r) (hR : Q.radius = (r:ℝ)*q.radius)
    {b : Wall} (hb : b ≠ .P) (z : ℝ) (w : Weight) :
    first (A.M z b Q) w =
      (r:ℝ)^(2-d) * first (A.M (z*(r:ℝ)^(2-d)) b q) (pull q.center Q.center r (by positivity) w) := by
  have he : Tendsto (fun i : ℕ => r*i) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun i => Nat.le_mul_of_pos_left i hr) tendsto_id
  have h₁ := A.net_limit hb z Q w
  have h₂ := ((A.net_limit hb (z*(r:ℝ)^(2-d)) q
    (pull q.center Q.center r (by positivity) w)).comp he).const_smul ((r:ℝ)^(2-d))
  have h := tendsto_nhds_unique (h₁.congr' (show ∀ᶠ i : ℕ in atTop,
      markAvg (net b d z (renorm d) Q i) w = (r:ℝ)^(2-d) •
        markAvg (net b d (z*(r:ℝ)^(2-d)) (renorm d) q (r*i))
          (pull q.center Q.center r (by positivity) w) from
      (eventually_gt_atTop 0).mono fun i hi => net_eq hr hR hi b z _ w)) h₂
  have := A.prob z b Q
  have := A.prob (z*(r:ℝ)^(2-d)) b q
  rw [avg_eq (A.has _ _ _),avg_eq (A.has _ _ _),h,Complex.smul_re,smul_eq_mul]

lemma translate (hR : Q.radius = q.radius) {b : Wall} (hb : b ≠ .P) (z : ℝ) (w : Weight) :
    first (A.M z b Q) w =
      first (A.M z b q) (pull q.center Q.center 1 one_pos w) := by
  simpa only [Nat.cast_one,Real.one_rpow,mul_one,one_mul] using
    A.scale (r:=1) one_pos (Q:=Q) (q:=q) (by simpa) hb z w

lemma push (hr : 0 < r) (hR : Q.radius = (r:ℝ)*q.radius)
    {b : Wall} (hb : b ≠ .P) (z : ℝ) (w : Weight) :
    first (A.M z b Q) (pull Q.center q.center (r:ℝ)⁻¹ (by positivity) w) =
      (r:ℝ)^(2-d) * first (A.M (z*(r:ℝ)^(2-d)) b q) w := by
  rw [A.scale hr hR hb z]
  congr 2
  have hfun : (fun x => w (zoom Q.center q.center (r:ℝ)⁻¹ (zoom q.center Q.center r x))) =
      w.toFun := by
    funext x
    rw [zoom_round _ _ (by positivity)]
  exact weight_ext hfun

lemma scale_F (hr : 0 < r) (hR : Q.radius = (r:ℝ)*q.radius)
    {b : Wall} (hb : b ≠ .P) (z : ℝ) :
    A.F b Q z = (r:ℝ)^(2-d) * A.F b q (z*(r:ℝ)^(2-d)) := by
  unfold F
  rw [A.scale hr hR hb z]
  congr 2
  apply weight_ext
  funext x
  by_cases hx : x ∈ q.inside <;> simp [pull,Square.window,zoom_inside (by positivity) hR,hx]

end Atlas
end Debye.Press
