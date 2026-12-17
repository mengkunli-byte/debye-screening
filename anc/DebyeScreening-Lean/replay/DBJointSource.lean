import DBPhaseControl
import DBSelection
import DBLevy
import DBUvVolume

/-! Mixed thermodynamic limit. The sole use of tightness is to choose one Dirichlet
lift. Local complex translations transport all the exact Laplacians to that lift;
the phase bound (neutral only on free walls) suffices to pass to general tests. -/
open MeasureTheory Filter Topology Set Finset
noncomputable section
namespace Debye
variable {d z C : ℝ} {ν : Family} {Z : Partitions} {μ : Law}

theorem finiteFamily.mixed_from_sources (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1)
    [IsProbabilityMeasure μ] (he : HasVertexExp μ)
    (hu : ∀ b, UniformVertexExp (ν b) Square.exhaust) (hm : ∀ b, VertexMoments (ν b) μ)
    {l : Filter Square} [l.NeBot] (hl : l ≤ Square.exhaust) (huD : MixedLimit l (ν .D) μ .D)
    (hc : ∀ b, ∃ C, 0 < C ∧ PhaseControl b (ν b) C) (b : Wall) :
    MixedLimit Square.exhaust (ν b) μ b := by
  have hprob : ∀ t q, IsProbabilityMeasure (ν t q) := hf.probability
  intro n k c f s w hneutral
  let t := Contour.comb c f
  let δ := fun j : ℕ => (1/2:ℝ)^j
  have hδ (j : ℕ) : 0 < δ j := by unfold δ; positivity
  choose u hn hclose using fun j => Test.source_dense hd t (ε:=(δ j)^2) (sq_pos_of_pos (hδ j))
  have hnear := hf.near_source hd hd1 he hu hm hl huD
  have aux (b' : Wall) (hb : b' = .D ∨ ∀ i, neutral (f i)) :
      ∃ A : ℝ, ∀ j, ∀ᶠ q in Square.exhaust,
        ‖Grid.charMixed (ν b' q) c f s w - oneSource (ν b' q) ((u j).source d) s w‖ ≤ δ j * A := by
    obtain ⟨R,hR,hχ⟩ := hc b'
    obtain ⟨B,hB⟩ := ExpMark.exp_total (hu b') w 2 zero_lt_two
    refine ⟨R+1+B,fun j => ?_⟩
    have hadm : b' = .D ∨ neutral (difference t ((u j).source d)) :=
      hb.imp_right fun hh => (comb_neutral c f hh).sub (hn j)
    filter_upwards [hB,hχ _ hadm ((δ j)^2) (sq_pos_of_pos (hδ j))] with q hw hq
    refine approx_mix ((hf _ _).linear hd) ((hf _ _).hasExp hd hd1) c f s w _ (hδ j)
      (C:=R+1) (hq.trans ?_) hw.2
    have hm : Test.mass (difference t ((u j).source d)) < (δ j)^2 := hclose j
    nlinarith
  obtain ⟨A,hA⟩ := aux b hneutral
  obtain ⟨B,hB⟩ := aux .D (.inl rfl)
  refine triangular_limit (A:=A) (B:=B)
    (f:=fun j q => oneSource (ν b q) ((u j).source d) s w)
    (x:=fun j => oneSource μ ((u j).source d) s w) (fun j => hnear b (u j) s w) hA ?_
  intro j
  exact le_of_tendsto
    ((huD n k c f s w (.inl rfl)).sub ((hnear .D (u j) s w).mono_left hl)).norm
    ((hB j).filter_mono hl)

theorem finiteFamily.joint_selection (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1)
    (hData : Marks.Data ν) (hEven : Marks.EvenOrder ν)
    (hD : FieldBudget (ν .D) Square.exhaust C)
    (hc : ∀ b, ∃ R, 0 < R ∧ PhaseControl b (ν b) R) :
    ∃ μ : Law, IsProbabilityMeasure μ ∧ HasVertexExp μ ∧
      ∀ b, MixedLimit Square.exhaust (ν b) μ b ∧ Joint b (ν b) μ ∧ VertexMoments (ν b) μ := by
  have hprob : ∀ b q, IsProbabilityMeasure (ν b q) := hf.probability
  have hu := hEven.uniform hf hd hd1
  let u := Ultrafilter.of Square.exhaust
  have hl : (u : Filter Square) ≤ Square.exhaust := Ultrafilter.of_le _
  obtain ⟨μ,hμ,he,_,huD,hm⟩ := hData.selection hf hD.coord (hu .D) u hl
  refine ⟨μ,hμ,he,fun b => ?_⟩
  have h := hf.mixed_from_sources hd hd1 he hu hm hl huD hc b
  exact ⟨h,h.bulk (fun q => (hf b q).hasExp hd hd1) he (hu b),hm b⟩

end Debye
#print axioms Debye.finiteFamily.joint_selection
