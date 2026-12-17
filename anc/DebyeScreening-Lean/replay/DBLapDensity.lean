import DBLapHarmony

/-! # Density of exact, neutral Cameron–Martin sources in real L²

The only test vector orthogonality we need is with other compactly
supported smooth functions. The proof therefore neither postulates nor
uses a representation theorem for weak harmonic distributions. -/
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Debye.Test

lemma vanish {h : L} (hh : h ∈ lapSpaceᗮ) (f : Test) :
    ⟪f.vec,h⟫ = 0 := by
  let U (n : ℕ) := {x : Plane | (n:ℝ) < ‖x‖}
  have hm (n : ℕ) : MeasurableSet (U n) :=
    measurableSet_lt measurable_const (measurable_id.norm)
  let v (n : ℕ) : L := ((Lp.memLp h).indicator (hm n)).toLp _
  have ht : Tendsto (fun n => ‖v n‖^2) atTop (𝓝 0) := by
    have he (n : ℕ) : ‖v n‖^2 = ∫ x, (U n).indicator (fun t => h t ^ 2) x := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [((Lp.memLp h).indicator (hm n)).coeFn_toLp] with x hx
      change v n x = _ at hx
      rw [hx,Real.inner_apply]
      by_cases hs : x ∈ U n <;> simp [hs,sq]
    simp only [he]
    rw [← integral_zero Plane ℝ (μ:=volume)]
    apply tendsto_integral_of_dominated_convergence (fun x => h x ^ 2)
    · intro n
      exact ((Lp.memLp h).integrable_sq.indicator (hm n)).aestronglyMeasurable
    · exact (Lp.memLp h).integrable_sq
    · intro n
      refine Eventually.of_forall fun x => ?_
      by_cases hs : x ∈ U n <;> simp [hs,sq_nonneg]
    · refine Eventually.of_forall fun x => ?_
      have hd : ∀ᶠ n : ℕ in atTop, ‖x‖ ≤ (n : ℝ) :=
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)
      apply tendsto_const_nhds.congr'
      filter_upwards [hd] with n hn
      exact (Set.indicator_of_notMem (show x ∉ U n from not_lt.mpr hn) _).symm
  obtain ⟨R,hR⟩ := f.2.2.isBounded.exists_norm_le
  let g := f.flipAt 0
  have hc : g.flipAt 0 = f := Subtype.ext <| funext fun x => by simp [g,flipAt]
  have hb (n : ℕ) : ‖⟪f.vec,h⟫‖ ≤ ‖g.vec‖ * ‖v n‖ := by
    let t : Plane := ((n:ℝ)+R+1,0)
    have hs (x : Plane) (hx : x ∉ U n) : (g.flipAt t).1 x = 0 := by
      change f.1 (0-(t-x)) = 0
      by_contra hn
      have ha := (le_max_left _ _).trans
        (show max ‖(0-(t-x)).1‖ ‖(0-(t-x)).2‖ ≤ R from
          hR _ (subset_tsupport _ hn))
      have hh : ‖x.1‖ ≤ (n:ℝ) := (le_max_left ‖x.1‖ ‖x.2‖).trans
        (show ‖x‖ ≤ (n:ℝ) from le_of_not_gt hx)
      simp only [t,Prod.fst_sub,Prod.fst_zero,Real.norm_eq_abs] at ha hh
      linarith [(abs_le.mp ha).1,(abs_le.mp hh).2]
    have he : ⟪(g.flipAt t).vec,h⟫ = ⟪(g.flipAt t).vec,v n⟫ := by
      rw [vec_inner,vec_inner]
      refine integral_congr_ae ?_
      filter_upwards [((Lp.memLp h).indicator (hm n)).coeFn_toLp] with x hx
      change v n x = _ at hx
      rw [hx]
      by_cases hx : x ∈ U n
      · rw [Set.indicator_of_mem hx]
      · rw [hs x hx,mul_zero,mul_zero]
    have he' := conv_constant hh g 0 t
    rw [hc] at he'
    rw [he',he,← norm_flip g t]
    exact norm_inner_le_norm _ _
  have hm : Tendsto (fun n => ‖g.vec‖ * ‖v n‖) atTop (𝓝 0) := by
    simpa using ht.sqrt.const_mul ‖g.vec‖
  exact norm_eq_zero.mp <| le_antisymm (ge_of_tendsto hm (Eventually.of_forall hb)) (norm_nonneg _)

theorem lap_closure (f : Test) : f.vec ∈ lapSpace.topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
  intro h hh
  rw [real_inner_comm]
  exact vanish hh f

theorem source_dense {d : ℝ} (hd : 0 < d) (f : Test) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Test, neutral (u.source d) ∧
      (∫ x, (f.1 x - (u.source d).1 x)^2) < ε := by
  obtain ⟨_,⟨g,rfl⟩,hg⟩ :=
    Metric.mem_closure_iff.mp (show f.vec ∈ closure (lapSpace : Set L) from f.lap_closure)
      _ (Real.sqrt_pos.mpr hε)
  have hk : 0 < stiffness d := by unfold stiffness; positivity
  let u := g.scale (-stiffness d)⁻¹
  have he : u.source d = g.lap := by
    refine Subtype.ext <| funext fun x => ?_
    change -stiffness d * (g.scale _).lap.1 x = _
    rw [lap_smul,mul_inv_cancel_left₀ (neg_ne_zero.mpr hk.ne')]
  refine ⟨u,source_neutral _ _,?_⟩
  rw [he]
  have hsub : (difference f g.lap).vec = f.vec - g.lap.vec := f.lp.toLp_sub g.lap.lp
  change (difference f g.lap).mass < ε
  rw [← norm_sq, hsub, ← dist_eq_norm]
  exact (Real.lt_sqrt (dist_nonneg)).mp hg

end Debye.Test
