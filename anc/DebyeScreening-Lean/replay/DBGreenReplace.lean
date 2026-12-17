import DBGreenResponses
import DBGreenExist

/-! Variational replacement of any number of separated microscopic
circles by smooth unit-mass sources, with the exact common offset. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.GreenCut
open Radial

variable {k : ℕ} {R a d : ℝ} {b : Wall} {q : Square} {f : Test}
  {x : Fin k → Plane} (C : ∀ i, GreenCut (x i) R) {c : Fin k → ℝ}

lemma transfer_bound {A B : Test → ℝ} {P : ℕ → Test} {r m e s t : ℝ}
    (hd : 0 < d) (hr : r ^ 2 = 1)
    (hA : AffineProbe A) (hs : IsLUB (variational b q d A) s)
    (ht : IsLUB (variational b q d B) t)
    (hp : ∀ n, tsupport (P n).1 ⊆ q.inside)
    (hw : ∀ v, Tendsto (fun n => (2*Real.pi)⁻¹ * pair (P n).1 v.1) atTop
      (𝓝 (r*(A v - B v))))
    (he : Tendsto (fun n => (2*Real.pi)⁻¹ * pair (P n).1 (P n).1) atTop (𝓝 e))
    (hm : Tendsto (fun n => A (P n)) atTop (𝓝 m)) :
    t ≤ s - (4*d*r*m - 2*d*e) := by
  apply ht.2
  rintro _ ⟨v,hv,rfl⟩
  let t₀ := 2*d*r
  let E₀ := energy d (energyRegion b q) v
  have h1 := ((hm.const_mul t₀).const_add (A v)).const_mul 2
  have h2 := (((hw v).const_mul (2*t₀)).add (he.const_mul (t₀^2))).const_mul ((2*d)⁻¹)
  have h3 := h2.const_add E₀
  have hbound := le_of_tendsto' (h1.sub h3) (b:=s) (fun n => by
    have hh := hs.1 (show 2 * A (transTest v (P n) t₀) -
        energy d (energyRegion b q) (transTest v (P n) t₀) ∈ _ from
        ⟨_,trans_allowed hv (hp n) t₀,rfl⟩)
    rw [hA v (P n) t₀,trans_energy v (P n) _ ((hp n).trans (energy_support _ _))] at hh
    convert hh using 1
    dsimp only [E₀,stiffness]
    field_simp
    ring)
  rw [le_sub_iff_add_le]
  convert hbound using 1
  dsimp only [t₀,E₀]
  field_simp
  ring_nf
  rw [hr]
  ring

theorem fixed_lub {s s₀ : ℝ} (hd : 0 < d) (ha : 0 < a) (h : a < R/4)
    (hx : ∀ i, x i ∈ q.core R) (hs : distinct x R)
    (h₀ : IsLUB (variational b q d (fun u =>
      (Probe.test (smooth f C c)).read q (centerProbe b q u))) s₀)
    (hε : IsLUB (variational b q d (circular b q f x c a)) s) :
    s + 2*d*(∑ i, (c i)^2)*Real.log a =
    s₀ + 4*d*volumeTerm C b q f c a - 2*d*(∑ i, (c i)^2 * (C i).E) := by
  have hw := U_weak C ha h hx b f c
  have hp := sumU_support C hx c ha
  have he := U_energy C ha h hs c
  have h₁ := transfer_bound hd (r:=1) (by norm_num)
    (affine_circular b q f x c a) hε h₀ hp (by simpa only [one_mul,regularizedF] using hw) he
    (U_circular C ha h hx hs b f c)
  have h₂ := transfer_bound hd (r:=-1) (by norm_num)
    (affine_read b q (.test (smooth f C c))) h₀ hε hp
    (by simpa only [neg_one_mul,neg_sub,regularizedF] using hw) he
    (U_regularized C ha h hx hs b f c)
  simp only [defect,mul_add,Finset.sum_add_distrib,← Finset.sum_mul] at h₁ h₂
  linarith only [h₁,h₂]

theorem replace_lub {s : ℝ → ℝ} {s₀ : ℝ} (hd : 0 < d) (hR : 0 < R)
    (hx : ∀ i, x i ∈ q.core R) (hs : distinct x R)
    (h₀ : IsLUB (variational b q d (fun u =>
      (Probe.test (smooth f C c)).read q (centerProbe b q u))) s₀)
    (hε : ∀ a : ℝ, 0 < a → a < R/4 →
      IsLUB (variational b q d (circular b q f x c a)) (s a)) :
    Tendsto (fun a => s a + 2*d*(∑ i, (c i)^2)*Real.log a) (𝓝[>] 0)
      (𝓝 (regularPart b q d f C c s₀)) := by
  have hv : Tendsto (volumeTerm C b q f c) (𝓝[>] 0) (𝓝 (volumeTerm C b q f c 0)) :=
    tendsto_finsetSum Finset.univ (fun i _ =>
      ((C i).T_integral (f.diff.continuous.sub (continuous_const (y:=avg b q f c)))).const_mul (c i))
  refine (((hv.const_mul (4*d)).const_add s₀).sub_const
    (2*d*(∑ i, (c i)^2 * (C i).E))).congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show 0 < R/4 by linarith))] with a ha h
  exact (fixed_lub C hd ha h hx hs h₀ (hε a ha h)).symm

end Debye.GreenCut

#print axioms Debye.GreenCut.fixed_lub
#print axioms Debye.GreenCut.replace_lub
