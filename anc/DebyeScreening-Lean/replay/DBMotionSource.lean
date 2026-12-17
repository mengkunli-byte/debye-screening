import DBMotionTest
import DBMotionCompare
import DBPhaseControl

/-! Reconstruct the real characteristic functional on exact Laplacians,
then use susceptibility and density for all tests. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye.Motion
variable {d z : ℝ} {μ : Law} {ν : Family} {Z : Partitions}
  [IsProbabilityMeasure μ] (T : Motion)

def charAt (μ : Law) (f : Test) := ∫ a, phase (a.1 f) ∂μ

private lemma source_eq (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1)
    (he : HasVertexExp μ) (hu : UniformVertexExp (ν .D) Square.exhaust)
    (hD : VertexMoments (ν .D) μ) (hm : MixedLimit Square.exhaust (ν .D) μ .D)
    (f : Test) : charAt μ (f.source d) = sourceMass d f *
      ∫ a, Twisting.kernel z (residue f true) (residue f false)
        (Fin.elim0 : Fin 0 → Weight) Fin.elim0 a ∂μ := by
  have h := hf.source_formula hd hd1 he hu hD f (k:=0) Fin.elim0 Fin.elim0
  have ht := hm 1 0 (fun _ => 1) (fun _ => f.source d) Fin.elim0 Fin.elim0 (.inl rfl)
  simpa only [oneSource,Grid.charMixed,Grid.probeMix,Fintype.sum_unique,one_mul,
    tiltedMark,Twisting.kernel,vertexProd,Finset.univ_eq_empty,Finset.prod_empty,
    mul_one,charAt,RealField] using tendsto_nhds_unique
      (show Tendsto (fun q => oneSource (ν .D q) (f.source d)
        (k:=0) Fin.elim0 Fin.elim0) Square.exhaust
        (𝓝 (oneSource μ (f.source d) (k:=0) Fin.elim0 Fin.elim0)) by
        simpa only [oneSource,Grid.charMixed,Grid.probeMix,Fintype.sum_unique,one_mul] using ht) h

lemma char_source (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1)
    (hz : 0 < z) (hc : Marks.Data ν) (he : HasVertexExp μ)
    (hu : UniformVertexExp (ν .D) Square.exhaust)
    (hP : VertexMoments (ν .P) μ) (hD : VertexMoments (ν .D) μ)
    (hm : MixedLimit Square.exhaust (ν .D) μ .D)
    (f : Test) : charAt μ (f.source d) = charAt μ (T.pull (f.source d)) := by
  rw [← T.pull_source,source_eq hf hd hd1 he hu hD hm,source_eq hf hd hd1 he hu hD hm,
    pull_residue,pull_residue,mass]
  congr 1
  have h := MarkTransport.twist_eq_integral (W:=T.pullW)
    (fun s w => T.moments hf hd hd1 hz hc hP s w)
    he he z (residue f true) (residue f false) (k:=0) Fin.elim0 Fin.elim0
  simpa only [Twisting.kernel,vertexProd,Finset.univ_eq_empty,Finset.prod_empty] using h

theorem char_limit (hχ : Susceptible μ) (hl : RealLinear μ) (he : HasVertexExp μ)
    {f : Test} {g : ℕ → Test} {δ : ℕ → ℝ}
    (hp : ∀ j, 0 < δ j) (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ j, (∫ x, (f.1 x - (g j).1 x)^2) ≤ (δ j)^2) :
    Tendsto (fun j => charAt μ (g j)) atTop (𝓝 (charAt μ f)) := by
  obtain ⟨C,hC,hb⟩ := hχ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (g:=fun j => δ j * (C+1)) ?_
    (by simpa using hδ.mul_const (C+1))
  intro j
  rw [norm_sub_rev]
  have hcomb : Contour.comb (fun _ : Fin 1 => 1) (fun _ => f) = f :=
    Subtype.ext (funext (fun x => by simp [Contour.comb,Contour.combfn]))
  have hr : (∫ a, deficit (difference f (g j)) a ∂μ) ≤ C * (δ j)^2 := by
    obtain ⟨hm,_,hh⟩ := hb (difference f (g j))
    refine (integral_mono (deficit_int _) ?_ (deficit_bound _)).trans
      (hh.trans (mul_le_mul_of_nonneg_left (h j) hC.le))
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  have hx := approx_mix hl he (fun _ : Fin 1 => 1) (fun _ => f) (k:=0)
    Fin.elim0 Fin.elim0 (g j) (hp j) (C:=C) (B:=1) (by rw [hcomb]; exact hr)
    (by simp [totalMark])
  simpa only [charAt,Grid.charMixed,Grid.probeMix,Fintype.sum_unique,one_mul,
    oneSource,vertexProd,Finset.univ_eq_empty,Finset.prod_empty,mul_one,RealField] using hx

theorem char_invariant (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1)
    (hz : 0 < z) (hc : Marks.Data ν) (he : HasVertexExp μ)
    (hu : UniformVertexExp (ν .D) Square.exhaust)
    (hP : VertexMoments (ν .P) μ) (hD : VertexMoments (ν .D) μ)
    (hm : MixedLimit Square.exhaust (ν .D) μ .D)
    (hχ : Susceptible μ) (hl : RealLinear μ) (f : Test) :
    charAt μ f = charAt μ (T.pull f) := by
  let δ (n : ℕ) := (1/2:ℝ)^n
  have hp (j : ℕ) : 0 < δ j := by unfold δ; positivity
  have hz' : Tendsto δ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose u _ hu' using fun j => Test.source_dense hd f (sq_pos_of_pos (hp j))
  have h₁ := char_limit hχ hl he (g:=fun j => (u j).source d) (f:=f) hp hz'
    (fun j => (hu' j).le)
  have h₂ := char_limit hχ hl he (g:=fun j => T.pull ((u j).source d)) (f:=T.pull f)
    hp hz' (fun j => (T.vol_preserving.integral_comp T.homeo.measurableEmbedding
      (fun x => (f.1 x - ((u j).source d).1 x)^2)).le.trans (hu' j).le)
  exact tendsto_nhds_unique (h₁.congr (fun j => T.char_source hf hd hd1 hz hc he hu hP hD hm _)) h₂

end Debye.Motion
