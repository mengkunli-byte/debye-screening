import DBWindRename
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Pins
open RealBox
variable {ι ν κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ν] [Fintype ν] [Fintype κ]
  {A B : RealBox ι} {X : RealBox ν} {F : (ι → ℝ) → ℝ} {T V O U : Finset ν}

namespace Reindex
variable (e : ν ↪ ι)

variable {p : ν} {c : ℝ}

theorem bill_le (h : Admits X Tᶜ) (ha : ∀ i,0 ≤ X.activity i)
    (ht : p ∈ T) (hc : 0 < c)
    (hl : ∀ x,B.weight (send e x) ≤ c * X.weight x)
    (he : ∀ x : ν → ℝ,x p = 0 → B.weight (send e x) = c * X.weight x)
    (hf : ∀ v,0 ≤ F v) (hi : Integrable (fun x => X.weight x * F (send e x))) :
    windBill B (univ.map e) (T.map e) F ≤
      (∫ x,X.weight x * F (send e x)) / fibre X Tᶜ 0 := by
  have h₁ : fibre B (univ.map e \ T.map e) 0 = c * fibre X Tᶜ 0 := by
    rw [← map_sdiff,show univ \ T = Tᶜ from by ext; simp,fibre_eq,
      fibre,← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp only [zero_add,he _ (put_not x (show p ∉ Tᶜ by simpa))]
  have h₂ : (∫ u,B.weight (put (univ.map e) u) * F (put (univ.map e) u)) =
      ∫ x,B.weight (send e x) * F (send e x) :=
    (integral e univ (fun y => B.weight y * F y)).trans
      (released (fun x => B.weight (send e x) * F (send e x)))
  have h₃ : (∫ x,B.weight (send e x) * F (send e x)) ≤ c * ∫ x,X.weight x * F (send e x) := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x =>
      mul_nonneg (show 0 ≤ B.weight _ from (Real.exp_pos _).le) (hf _))
      (hi.const_mul c) (ae_of_all _ fun x => ?_)
    change B.weight (send e x) * F (send e x) ≤ c * (X.weight x * F (send e x))
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hl x) (hf _)
  rw [windBill,h₁,h₂]
  exact (div_le_div_of_nonneg_right h₃ (mul_nonneg hc.le (h.pos ha 0).le)).trans_eq
    (mul_div_mul_left _ _ hc.ne')

theorem local_pay (P : Vessel ν) {H J : Finset ν} {p : ν}
    (ht : p ∈ T) (hh : H.Nonempty) (ho : O.Nonempty)
    (h₁ : Screen P.B T H O J) (h₂ : Isolates P.B Oᶜ V)
    (htv : T ⊆ V) {K : ℝ} (hk : P.logPair H O ≤ K)
    (hr : rat A (V.map e) (T.map e) = rat P.B V T)
    {E : ℝ} (hE : 0 ≤ E)
    (hprice : windBill B (univ.map e) (T.map e) F ≤ P.free * E / fibre P.B Tᶜ 0) :
    rat A (V.map e) (T.map e) * windBill B (univ.map e) (T.map e) F ≤ Real.exp K * E := by
  have hi : T.Nonempty := ⟨_,ht⟩
  have hp := Real.exp_le_exp.mpr ((P.guard h₁ hi hh).trans hk)
  have hq := P.amount_pos T
  rw [P.amount_of hi] at hq
  rw [P.exponent,union_comm, P.pinned ho,P.amount_of hi,
    h₂.rat_eq (P.interior _ ho) P.pos htv] at hp
  have hz := ((P.interior _ ho).mono h₂.sub).rat_pos P.pos T
  rw [hr]
  refine (mul_le_mul_of_nonneg_left hprice hz.le).trans ?_
  convert mul_le_mul_of_nonneg_right hp hE using 1
  rw [div_div_eq_mul_div]
  ring

end Reindex
end Debye.Pins
