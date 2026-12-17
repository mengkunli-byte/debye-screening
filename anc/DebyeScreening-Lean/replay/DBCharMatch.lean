import DBCoreRing
import DBGreenExist

/-! Pointwise convergence of all the Fourier densities, with the same
angle and the same finite Gaussian part, on separated interior tuples.
No double limit: the volume is fixed throughout. -/
open MeasureTheory Filter Topology Real Finset
noncomputable section
namespace Debye
open Radial GreenCut Grid
variable {d a R : ℝ} {q : Square} {b : Wall} {k l : ℕ}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Probe → ℝ}
  {x : Fin k → Plane}

lemma cut_radius (hx : ∀ i, x i ∈ q.inside) (hi : Function.Injective x) :
    ∃ R : ℝ, 0<R ∧ (∀ i, x i ∈ q.core R) ∧ distinct x R := by
  have hz : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he : ∀ᶠ z in 𝓝[>] (0:ℝ), 0<z ∧ (∀ i, x i ∈ q.core z) ∧ distinct x z := by
    refine Eventually.and self_mem_nhdsWithin (Eventually.and ?_ ?_)
    · refine eventually_all.mpr fun i => ?_
      have ht : ‖x i-q.center‖+0 < q.radius := by rw [add_zero]; exact hx i
      exact (tendsto_const_nhds.add hz).eventually (gt_mem_nhds ht)
    · unfold distinct
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases h : i=j
      · exact Eventually.of_forall fun _ hn => (hn h).elim
      have hp : 0 < sep (x i) (x j) := (dist_pos.mpr (hi.ne h)).trans_le (sep_ge _ _)
      have ht := hz.const_mul (2:ℝ)
      rw [mul_zero] at ht
      exact (ht.eventually (gt_mem_nhds hp)).mono fun _ h' _ => h'
  exact he.exists

lemma gaussian_factor {α : Type} {l : Filter α} {f : α → ℝ} {t : ℝ} (h : Tendsto f l (𝓝 t)) :
    Tendsto (fun i => (exp (-(f i)/2):ℂ)) l (𝓝 (exp (-t/2):ℂ)) :=
  (Complex.continuous_ofReal.tendsto _).comp
    ((Real.continuous_exp.tendsto _).comp (h.neg.div_const _))

theorem GaussianBox.char_match (hg : GaussianBox b q d μ X)
    (hd : 0 < d) (hb : b ≠ .P) (c : Fin l → ℝ)
    (f : Fin l → Test) (s : Fin k → Bool) (x : Fin k → Plane)
    (hx : ∀ i, x i ∈ q.inside) (hi : Function.Injective x) :
    ∃ z : ℂ, Tendsto (fun a => mixedRing μ X d a c f s x) (𝓝[>] 0) (𝓝 z) ∧
      ∀ p : ∀ N, Fin k → Row q N, (∀ i, tracks q (x i) (fun N => p N i)) →
        Tendsto (fun N => mixedAtom (bareGrid b d q N) q.center (mesh N) d (renorm d)
          c f s (p N)) atTop (𝓝 z) := by
  obtain ⟨R,hR,hr,hs⟩ := cut_radius hx hi
  let C : ∀ i, GreenCut (x i) R := fun i => Classical.choice (GreenCut.exist _ hR)
  obtain ⟨t₀,ht₀⟩ := hg.single_lub (smooth (comb f c) C (marks s))
  let u := (∫ y in q.inside, (comb f c).1 y) + ∑ i,marks s i
  refine ⟨(exp (-(regularPart b q d (comb f c) C (marks s) t₀)/2):ℂ) * angleWall b u,?_,?_⟩
  · choose t ht hta using hg.ring_lub c f s x
    have hr' := GreenCut.replace_lub C hd hR hr hs ht₀ (s:=t) (fun a _ _ => ht a)
    refine ((gaussian_factor hr').mul_const (angleWall b u)).congr' ?_
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hR)] with a ha haR
    refine (hta a ha ?_).symm
    intro i
    exact lt_trans (add_lt_add_right (show a < R from haR) _) (hr i)
  · intro p hp
    choose t ht hta using fun N => bareGrid_char hd hb (charged q N (comb f c) (p N) (marks s))
    have hv := Grid.replace_lub C hd hb hr hs hp ht₀ ht
    have hθ := ((angleWall_cont b).tendsto u).comp (total_charged q (comb f c) p (marks s))
    refine ((gaussian_factor hv).mul hθ).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
    simp only [Function.comp_apply]
    rw [atom_read,charged_source,hta,renorm]
    exact (scaled_gaussian d Pot.drift (by unfold mesh; positivity) s _ _).symm

end Debye
