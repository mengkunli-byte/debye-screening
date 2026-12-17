import DBWindMotion
import DBWindProd

/-! Periodic comparison with a one-island test bound.
All parameters are independent of the cardinality of the island family. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Pins
open RealBox
variable {ι κ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ] {I J : Finset ι}
  {A B : RealBox ι} {F G : (ι → ℝ) → ℝ}

namespace Quilt
variable (Q : Quilt ι κ)


open Winding

theorem compare (h : B.Grounded) (ha : ∀ i,0 ≤ B.activity i)
    (ht : Q.ties B) (hd : Disjoint I Q.S)
    {c : ℝ} (hc : 0 < c) (hl : Q.wind.Gap B (I ∪ Q.S)ᶜ c)
    (V : κ → Finset ι) (hi : Islands B Iᶜ univ V) (hv : ∀ i,Q.T i ⊆ V i)
    (f : κ → (ι → ℝ) → ℝ) (hf : ∀ i, TestOn (f i) (Q.T i))
    (hp : ∀ i (x y : ι → ℝ) (k : ℤ),
      (∀ j ∈ Q.T i, y j = x j + 2*Real.pi*(k:ℝ)) → f i y = f i x)
    (M : κ → ℝ) (hm : ∀ i,0 ≤ M i)
    (hs : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ i, rat B (V i) (Q.T i) *
      windBill (Q.cut B r) (Q.D i) (Q.T i) (Q.gated f i) ≤ M i) :
    (∫ x,∏ i,f i x ∂B.law) ≤ ∏ i,toll*theta c*M i := by
  have he := (admits_all h Iᶜ).rat_pos ha Q.S
  have hfg i : TestOn (Q.gated f i) (Q.T i) := (hf i).gate (Q.core i)
  have hp' (x : ι → ℝ) k : (∏ i,f i (x+Q.wind.offset k)) = ∏ i,f i x := by
    apply prod_congr rfl
    intro i _
    exact hp i _ _ (k i) (by intro j hj; rw [Pi.add_apply,Q.offset k hj])
  have hprice : 0 ≤ (∏ i,M i)/rat B Iᶜ Q.S :=
    div_nonneg (prod_nonneg fun i _ => hm i) he.le
  rw [prod_mul_distrib,prod_const,card_univ]
  rw [show (toll * theta c) ^ Fintype.card κ * (∏ i,M i) =
    (toll*theta c)^Fintype.card κ * rat B Iᶜ Q.S * ((∏ i,M i)/rat B Iᶜ Q.S) from by
    rw [mul_assoc,mul_div_cancel₀ _ he.ne']]
  apply Q.wind.compare h ha hd hc hl (test_prod (fun i _ => hf i))
    (test_prod (fun i _ => hfg i)) (Q.gate_eq f) hp' Q.stake hprice
  intro r hr hr'
  have ht' := Q.restore h ha ht hr
  refine ⟨_,ht',Q.spring B r,?_⟩
  rw [Q.fees f ht'.bot ht'.pos (Q.islands B r) hf,le_div_iff₀ he,mul_comm, S,
    hi.rat_prod (fun i _ => hv i) (admits_all h _) ha,←prod_mul_distrib]
  refine prod_le_prod₀ ?_ (fun i _ => hs r hr hr' i)
  intro i _
  exact mul_nonneg ((admits_all h _).rat_pos ha _).le
    (windBill_nonneg (admits_all ht'.bot _) ht'.pos _ ((hfg i).mono (Q.inner i)))

end Quilt
end Debye.Pins
