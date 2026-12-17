import DBZoneCost
/-! Only a cofinal subsequence in each arithmetic progression is needed to
transfer the macroscopic strips.  The mesh limit is still the inner limit. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped Classical
namespace Debye.Cross
open Grid RealBox
variable {β z bK K C L t : ℝ}

def Slices (β z bK : ℝ) : Prop :=
  ∀ B:ℕ,0<B → ∀ ε:ℝ,0<ε → ∃ᶠ r:ℕ in atTop, ∀ᶠ N:ℕ in atTop,
    ∀ f : Heights (side (B*r*N)) → ℝ, Measurable f → (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
      (∫ v, f (principalLift univ (Real.pi/4) v) ∂reference β z bK (B*r) N) ≤
        (∫ v, f v ∂(massive β z bK (B*r) N).law) + ε

theorem ThinLimit.spliced (h : ThinLimit β z bK K C) (hd : 0 < β)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hw : Slices β z bK) : Macro β z bK := by
  intro ε hε
  obtain ⟨S⟩ := schedule_exists 112 hK hC (by positivity : 0 < ε/4)
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.1 (h S.G.η S.G.ηpos S.L)
  apply frequently_atTop.2
  intro q
  let m := max S.N (S.L+S.G.K)
  obtain ⟨k,hk,hv⟩ := frequently_atTop.1
    (hw (4*2^m) (by positivity) (ε/2) (by positivity)) (max (max r₀ q) 1)
  let r := k*2^m
  have hk' : 0 < k := by omega
  have hr : k ≤ r := Nat.le_mul_of_pos_right _ (by positivity)
  have hr' : r₀ ≤ r := by omega
  have hr0 : 0 < r := by omega
  obtain ⟨h₁,h₂⟩ := S.start hk' (le_refl m)
  rw [show 4*2^m*k=4*r by dsimp [r];ring] at hv
  refine ⟨4*r,by omega,?_⟩
  filter_upwards [hr₀ r hr',hv,eventually_gt_atTop 0] with N hN hwN hN'
  let B := massive β z bK (4*r) N
  have hg : B.Grounded := warm hd (by positivity) hN'
  have : IsProbabilityMeasure B.marked := B.marked_prob hg
  have he := (measureReal_mono (μ:=B.marked)
    (two_directions (β:=β) (z:=z) (bK:=bK) hN' hr0)).trans
      (measureReal_union_le _ _)
  have hp : massiveCost β z bK (4*r) N ≤ ε/2 :=
    he.trans ((add_le_add ((hN false).tail S hd hr0 hN' hK hC h₁ h₂)
      ((hN true).tail S hd hr0 hN' hK hC h₁ h₂)).trans (by linarith))
  have hl := hwN (raw _ (inner (4*r*N)) (4*r*N) (0,0)) (raw_meas _) (raw_bounds _ hg)
  rw [massiveCost,span_eval _ hg] at hp
  exact hl.trans (by linarith)

namespace Cordon
theorem WallLimit.decay_slices {L₁ L₂ M A : ℝ} (w : WallLimit β z bK t K L C)
    (hd : 0 < β) (hD : GridChi β z bK L₁)
    (hχ : Grid.NeutralChi β z bK L₂) (hL₂ : 0 ≤ L₂)
    (ha : Grid.AngleRisk β z bK) (hw : Slices β z bK)
    (hp : PotCompare β z bK M) (hM : 0 < M)
    (hr : PositiveCompare β z bK A) (hA : 0 ≤ A)
    (ht : 0 < t) (hk : 0 < K) (hl : 0 < L) (hC : 0 ≤ C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ConnectionDecay β z bK ρ := by
  have hc : 0 < (1/K)^2/L := by positivity
  exact bulk_decay hd hM hL₂ hD hχ ha
    ((hr.thin ((w.corridor hd ht hk hl).pairs hd ht hc hC) hd).spliced
      hd (cost_nonneg ht hc hC) hA hw) hp
end Cordon
end Debye.Cross
