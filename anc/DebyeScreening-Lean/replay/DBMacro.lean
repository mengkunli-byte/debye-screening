import DBTraverse

/-!
# From disjoint positive-mass strips to the principal free-box test

All inputs use the actual finite Gibbs measures. The side length tends
to infinity only after applying the small-mesh estimates. -/

open Finset MeasureTheory Filter
open scoped Classical
noncomputable section
namespace Debye.Cross
open Grid RealBox

variable {r N L : ℕ} {β z bK η K C ε : ℝ} {b : Bool}

/-- At one scale: a connected-pair estimate in the bulk, one for each of
the separate boxes, and a product comparison for separated boxes.
In particular no small probability of a diameter event is assumed. -/
structure ThinInputs (β z bK K C η : ℝ) (L r N : ℕ) (b : Bool) : Prop where
  large : Pairs (massive β z bK (4*r) N) b N (unitZone (4*r)) K
  small : ∀ D, Eligible (unitZone (4*r)) η r L D →
    Pairs (cutBox (massive β z bK (4*r) N) b N D) b N
      (stripCells (side (4*r*N)) b N η D) K
  cost : ∀ (S : Finset Position) (U : Position → Strip),
    (∀ u ∈ S, Eligible (unitZone (4*r)) η r L (U u)) →
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (U u).Apart (U v)) →
    (massive β z bK (4*r) N).marked.real
        (⋂ u ∈ S, stripEvent (side (4*r*N)) b N η (U u)) ≤
      ∏ u ∈ S, C*(cutBox (massive β z bK (4*r) N) b N (U u)).marked.real
        (gate (cutBox (massive β z bK (4*r) N) b N (U u)) b N η (U u))

def ThinLimit (β z bK K C : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ L : ℕ,
    ∀ᶠ r in (atTop : Filter ℕ), ∀ᶠ N in (atTop : Filter ℕ), ∀ b : Bool,
      ThinInputs β z bK K C η L r N b

theorem ThinInputs.compare (h : ThinInputs β z bK K C η L r N b)
    (hd : 0 < β) (hs : 0 < 4*r) (hN : 0 < N) (hK : 0 ≤ K) (hC : 0 ≤ C) :
    Compare (massive β z bK (4*r) N).marked (stripEvent (side (4*r*N)) b N η)
      (stripTrial β z bK (4*r) N b η hd hs hN) (unitZone (4*r)) η r L K C := by
  refine ⟨hC,?_,?_,h.cost⟩
  · exact fun D hD => (h.small D hD).pair_control (cut_warm hd hs hN) hK
  · intro D _ ω hω
    exact strip_cert (B:=cutBox (massive β z bK (4*r) N) b N D)
      (filter_subset _ _) hN hω

theorem ThinInputs.tail (S : Schedule 112 K C ε)
    (h : ThinInputs β z bK K C S.G.η S.L r N b)
    (hd : 0 < β) (hr : 0 < r) (hN : 0 < N) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (h₁ : S.N ≤ r) (h₂ : 2^(S.L+S.G.K) ∣ r) :
    (massive β z bK (4*r) N).marked.real (traverse r N b) ≤ ε := by
  have hs : 0 < 4*r := by positivity
  have hb : (massive β z bK (4*r) N).Grounded := warm hd hs hN
  have := (massive β z bK (4*r) N).marked_prob hb
  exact S.bound h₁ h₂ (h.compare hd hs hN hK hC)
    (h.large.pair_control hb hK) (unitZone_wide _) (fun _ hw => traverse_path hN hw)

theorem ThinLimit.limit (h : ThinLimit β z bK K C) (hd : 0 < β)
    (hK : 0 ≤ K) (hC : 0 ≤ C) : WarmMacro β z bK := by
  intro ε hε
  obtain ⟨S⟩ := schedule_exists 112 hK hC (by positivity : 0 < ε/2)
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.1 (h S.G.η S.G.ηpos S.L)
  apply frequently_atTop.2
  intro q
  let m := max (max S.N (S.L+S.G.K)) (max q r₀)
  let r := 1000*2^m
  have hr : 0 < r := by unfold r; positivity
  have hml : m ≤ r := (Nat.lt_two_pow_self).le.trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 1000))
  have hq : q ≤ r := by unfold m at hml; omega
  have hr' : r₀ ≤ r := by unfold m at hml; omega
  obtain ⟨h₁,h₂⟩ := S.start (by decide : 0 < 1000) (le_max_left _ _ :
    max S.N (S.L+S.G.K) ≤ m)
  refine ⟨4*r,by omega,?_⟩
  filter_upwards [hr₀ r hr',eventually_gt_atTop 0] with N hN hN'
  let B := massive β z bK (4*r) N
  have : IsProbabilityMeasure B.marked := B.marked_prob (warm hd (by positivity) hN')
  have he := (measureReal_mono (μ:=B.marked)
    (two_directions (β:=β) (z:=z) (bK:=bK) hN' hr)).trans
      (measureReal_union_le _ _)
  exact he.trans ((add_le_add ((hN false).tail S hd hr hN' hK hC h₁ h₂)
    ((hN true).tail S hd hr hN' hK hC h₁ h₂)).trans (by linarith))

theorem screening_of_analytic_inputs {L' C' K' : ℝ}
    (hd : 0 < β) (hD : GridChi β z bK L')
    (hχ : Grid.NeutralChi β z bK C') (hC' : 0 ≤ C')
    (ha : Grid.AngleRisk β z bK) (hw : WeakMass β z bK)
    (hc : PotCompare β z bK K') (hK' : 0 < K')
    (h : ThinLimit β z bK K C) (hK : 0 ≤ K) (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ConnectionDecay β z bK c :=
  bulk_decay hd hK' hC' hD hχ ha ((h.limit hd hK hC).remove_mass hd hw) hc

end Debye.Cross
