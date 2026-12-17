import DBPlateau

/-! Volume limits of the finite plateau error, along any filter.
In particular the inner eventually condition may be an arbitrarily
fine mesh at each *fixed* physical volume. -/
noncomputable section
open Filter Topology
namespace Debye.Cross

theorem exhaust {ι : Type*} {l : Filter ι} {A : ι → ℝ} {n : ι → ℕ}
    {D V : ℝ} (hn : Tendsto n l atTop)
    (ha : ∀ᶠ i in l, A i ≤ Real.exp (-D) + Real.exp (-(n i:ℝ)/8) + 16*V/mass (n i)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, A i ≤ Real.exp (-D) + ε := by
  have ht : Tendsto (fun i => (n i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have ht' : Tendsto (fun i => -(n i:ℝ)/8) l atBot := by
    simp only [neg_div]
    exact tendsto_neg_atTop_atBot.comp (ht.atTop_div_const (by norm_num : (0:ℝ)<8))
  have hu : Tendsto (fun i => Real.exp (-(n i:ℝ)/8)) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ht'
  have hm : Tendsto (fun i => mass (n i)) l atTop := by
    refine tendsto_atTop_mono (f:=fun i => (n i:ℝ)) ?_ ht
    intro i
    rw [mass,square_card]
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) (n i)]
  have hv : Tendsto (fun i => 16*V/mass (n i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hm
  intro ε hε
  filter_upwards [ha,(hu.add hv).eventually (gt_mem_nhds (by simpa using hε : (0:ℝ)+0 < ε))]
    with i hi hε'
  change Real.exp (-(n i:ℝ)/8) + 16*V/mass (n i) < ε at hε'
  linarith

end Debye.Cross
