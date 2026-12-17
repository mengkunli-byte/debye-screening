import DBScaledBounds

/-!
# A single rate for all activities

Only the pressure gap and the lattice connection bound at activity one
enter. Neutral susceptibility at other activities is used at short distances.
This file makes no assertion that any of these three inputs has been proved.
-/
open MeasureTheory Filter
noncomputable section
namespace Debye
open Grid
variable {d C c : ℝ} {ν : Family} {Z : Partitions} {μ : Law}

theorem activity_rescale {d z : ℝ} (hd : d < 1) (hz : 0 < z) :
    z * (z ^ ((2 - d)⁻¹)) ^ (d-2:ℝ) = 1 := by
  have he : (2 - d)⁻¹ * (d - 2) = -1 := by rw [show d-2=-(2-d) by ring,mul_neg,inv_mul_cancel₀ (by linarith : 2-d ≠ 0)]
  rw [←Real.rpow_mul hz.le,he,Real.rpow_neg_one,mul_inv_cancel₀ hz.ne']

theorem scale_bulk (hf : finiteFamily d 1 ν Z) (hd : 0 < d) (hd1 : d < 1)
    (hc : 0 < c) (hb : Bulk μ c) (hw : FixedWindows μ c)
    (hp : WideProducts μ c) (hs : WideSingles μ c) (hv : AllLimits ν μ)
    (z : ℝ) (hz : 0 < z) (hC : 0 < C) (hχ : NeutralChi d z (renorm d) C) :
    (∃ ν Z, finiteFamily d z ν Z) ∧
    ∃ μ : Law, Bulk μ (rate d z c) ∧ ∀ ν Z, finiteFamily d z ν Z →
        identification d z ν Z ∧ AllLimits ν μ := by
  let r : ℝ := z^((2-d)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos hz _
  let ν' : Family := fun b q => (ν b (Dilation.box r hr q)).map (Dilation.map r hr d)
  let Z' : Partitions := fun b q => Z b (Dilation.box r hr q)
  let μ' : Law := μ.map (Dilation.map r hr d)
  have hμ := hb.probability
  have hμ' : IsProbabilityMeasure μ' := (Measure.isProbabilityMeasure_map_iff
    (Dilation.measurable_map r hr d).aemeasurable).mpr hμ
  have hf' : finiteFamily d z ν' Z' := hf.dilate hr (activity_rescale hd1 hz)
  have hv' : AllLimits ν' μ' := fun b =>
    ⟨(hv b).1.dilate r hr d,(hv b).2.dilate r hr d⟩
  have hν' : ∀ b q, IsProbabilityMeasure (ν' b q) := hf'.probability
  have hD := (hv' .D).1
  have hm := hf'.meshD hd hd1
  obtain ⟨hl,heven⟩ := hm.basic hd hD.realLimit
  have ht := hD.realLimit.operator (hf'.neutral_controls hd hd1 hz hC hχ).1
    (by positivity) heven
  have he : EuclideanLaw μ' := Dilation.euclidean r hr d hb.euclidean
  have hrp := hm.reflection hd hD
  have hwin : FixedWindows μ' (c*r) := Dilation.windows r hr d hw
  have hg := hwin.gap hrp he.stationary
  have hou := OS.hilbert_of_law hrp he.stationary (mul_pos hc hr) (ht.continuous_bracket hl) hg
  obtain ⟨hp',hs'⟩ := hf'.local_bounds hd hd1 hz hC hχ (hv' .D).2
  have hh := homogeneous_of_mesh (hf.markMesh hd hd1) (hv .D).2
  have hprod := Dilation.products r hr d hh hp hc hp'
  have hsing := Dilation.singles r hr d hs hc hs'
  have hρ := hsing.density (hf'.markMesh hd hd1) (hv' .D).2.marks
  refine ⟨⟨ν',Z',hf'⟩,μ',⟨hμ',hl,ht,he,hrp,hwin.unit,hprod,hρ,hg,hou⟩,?_⟩
  intro ν₁ Z₁ hf₁
  refine ⟨identify_plane hd hd1 hz hf₁,?_⟩
  rw [←(hf'.unique hf₁).1]
  exact hv'

theorem screening_of_three
    (gap : ∀ {d : ℝ}, 0 < d → d < 1 → ∀ ν Z, finiteFamily d 1 ν Z → SingleGap ν)
    (neutral : ∀ {d z : ℝ}, 0 < d → d < 1 → 0 < z → ∃ C, 0 < C ∧ NeutralChi d z (renorm d) C)
    (path : ∀ {d : ℝ}, 0 < d → d < 1 → ∃ c, 0 < c ∧ ConnectionDecay d 1 (renorm d) c) :
    ScreeningTarget := by
  intro d hd hd1
  obtain ⟨ν,Z,hf⟩ := finite_exists hd hd1 1
  obtain ⟨C,hC,hχ⟩ := neutral hd hd1 zero_lt_one
  obtain ⟨c,hc,hp⟩ := path hd hd1
  obtain ⟨μ,hb,hw,hv⟩ := hf.bulk hd hd1 zero_lt_one (gap hd hd1 ν Z hf) hC hχ hc hp
  have hg := hχ.to_whole.to_dir hd zero_le_one
  have hprod := wideProducts hd hd1 zero_le_one (by positivity) hg hp
    (hf.markMesh hd hd1) (hv .D).2.marks
  have hsing := wideSingles hd hd1 zero_le_one (by positivity) hg hp
    (hf.markMesh hd hd1) (hv .D).2.marks
  refine ⟨c,hc,?_⟩
  intro z hz
  obtain ⟨K,hK,hk⟩ := neutral hd hd1 hz
  exact scale_bulk hf hd hd1 hc hb hw hprod hsing hv z hz hK hk
end Debye
