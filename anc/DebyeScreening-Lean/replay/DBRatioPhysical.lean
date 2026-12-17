import DBRatioPlasma

/-! The connected, sign-resolved factorial two-point function in the neutral
plasma. A single density works on every separated pair of unit windows. -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.Plasma
variable {d z Z c : ℝ} {Q q r : Square} {ν μ : Law}


def Represents (d z : ℝ) (s t : Bool) (ρ : Plane × Plane → ℂ) (q r : Square) :=
  IntegrableOn ρ (q.closed ×ˢ r.closed) ∧
    ∀ w u : Weight,w.localTo q → u.localTo r →
      Tendsto (fun Q=>connected d z Q s t w u) Square.exhaust
        (𝓝 (∫ xy in q.closed ×ˢ r.closed,w xy.1 * u xy.2 * ρ xy))

def Cluster (d z c : ℝ) : Prop :=
  ∃ C : ℝ,0<C ∧ ∀ s t : Bool, ∃ ρ : Plane × Plane → ℂ,
    ∀ (q r : Square) (D : ℝ), UnitPair q r D →
      Represents d z s t ρ q r ∧
      ∀ᵐ xy ∂volume.restrict (q.closed ×ˢ r.closed),‖ρ xy‖ ≤ C*Real.exp (-c*D)

lemma physical_factor (z : ℝ) : ‖((z:ℂ)/2)^2‖=(z/2)^2 := by
  rw [norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs]
  norm_num [div_pow,sq_abs]

theorem connected_cluster {F : Family} {Z : Partitions}
    (hf : finiteFamily d z F Z) (hi : identification d z F Z)
    (hv : VertexMoments (F .P) μ) (hd : PairDensity μ c) (hz : 0<z) :
    Cluster d z c := by
  obtain ⟨C,hC,h⟩ := hd
  refine ⟨(z/2)^2*C,by positivity,fun s t=>?_⟩
  obtain ⟨ρ,hρ⟩ := h s t
  refine ⟨fun x=>((z:ℂ)/2)^2 * ρ x,fun q r D hD=>?_⟩
  obtain ⟨hi',hb,he⟩ := hρ q r D hD
  constructor
  · refine ⟨hi'.const_mul _,?_⟩
    intro w u hw hu
    have hn := limit_connected hf hi hv s t w u (unit_disjoint hD hw hu)
    rw [he _ _ (adapt_local s w hw) (adapt_local t u hu),←integral_const_mul] at hn
    simp only [adapt_apply] at hn
    simp_rw [show ∀ xy:Plane × Plane,w xy.1*u xy.2*(((z:ℂ)/2)^2*ρ xy)=
        ((z:ℂ)/2)^2*(w xy.1*u xy.2*ρ xy) from fun _=>by ring]
    exact hn
  · filter_upwards [hb] with xy hx
    rw [norm_mul,physical_factor,mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)

theorem physical_of_screening (h : ScreeningTarget) (d : ℝ) (hd : 0 < d) (hd1 : d < 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z : ℝ,0 < z → Expansions d z ∧ Cluster d z (rate d z c₀) := by
  obtain ⟨c₀,hc,h⟩ := h d hd hd1
  refine ⟨c₀,hc,fun z hz=>?_⟩
  obtain ⟨⟨F,Z,hF⟩,μ,hμ,h⟩ := h z hz
  obtain ⟨hi,hv⟩ := h F Z hF
  exact ⟨expansions hF hi,connected_cluster hF hi (hv .P).2 hμ.density hz⟩

end Debye.Plasma

