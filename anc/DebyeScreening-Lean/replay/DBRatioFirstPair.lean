import DBRatioFirstSetup

/-! First-pair estimates: either a one-patch real variance, or no
bulk assumption at all in the period-normalized massless box. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Slits
open Grid Grid.Poisson Pins RealBox Shell
open scoped Classical
variable {n m N R : ℕ} {d A t : ℝ} {b : Wall} {H X : Finset (Site n)}
   {c i j : Site n} {P : SquareBlock n m} {B : RealBox (Site n)}

variable {p : Site n} {I : Finset (Site n)}


namespace Setup
variable {bK M Z V : ℝ} {ℓ : ℕ} {Y : Finset (Site n)}

theorem period (u : Setup X c N ℓ d bK M Z 0 A) (p : Site n)
    (hx : X.Nonempty) (hy : Y.Nonempty) (hFar : ∀ i∈Y,4*N < rangeOf c i) :
    (Cross.periodBox p u.pos u.act).logPair X Y ≤
       firstPrice (budget d bK M Z ℓ) (liftExpense d) := by
  obtain ⟨P,hp⟩ := u.block
  have hd := apart hp hFar
  have h : Admits (box n d A 0 .N) P.points :=
    (Cross.free_admit u.pos A Y hy).mono
      (fun _ ht => mem_compl.mpr (disjoint_left.mp hd ht))
  obtain ⟨ho,hn⟩ := u.phases hp h
  exact Vessel.first_bound (Cross.periodBox p u.pos u.act) (u.inside hp) hy hd
    (budget_pos _ _ _ _ _) ho hn
    (initial_floor hp h p u.pos u.act u.pins hx (budget_pos _ _ _ _ _) ho hn)

theorem massive (u : Setup X c N ℓ d bK M Z t A)
    (hg : B.Grounded) (ha : ∀ i,0 ≤ B.activity i)
    (hf : Focus B (box n d A t b) (region c (4*N)))
    (hv : (∫ x,(∑ i∈region c (4*N),x i)^2 ∂B.law) ≤ V*(N:ℝ)^4)
    (hx : X.Nonempty) (hy : Y.Nonempty) (hFar : ∀ i∈Y,4*N < rangeOf c i) :
    (Vessel.massive B hg ha).logPair X Y ≤ firstPrice (budget d bK M Z ℓ) (energyPrice d V) := by
  obtain ⟨P,hp⟩ := u.block
  obtain ⟨L,hL,hC⟩ := u.cover P
  have hi : P.points=region c (4*N) := by ext i;rw [hp.mem,in_region]
  rw [←hi] at hf hv
  have hv' : (∫ x,(∑ i∈P.points,x i)^2 ∂(ground B ∅).law) ≤ V*(N:ℝ)^4 := by
    rwa [no_history]
  have hr := hp.receipt (u.levels hp) hC hL hf (admits_all hg _) hv' u.pins
  rw [no_history] at hr
  refine Vessel.first_bound (Vessel.massive B hg ha) (u.inside hp) hy
    (apart hp hFar) hr.c hr.old hr.new ?_
  have hh := average_floor hg ha (u.inside hp) hr.c hr.old hr.new hr.avg
  rw [Vessel.amount_of _ hx]
  rw [rat_all] at hh
  exact hh

end Setup
end Debye.Slits
#print axioms Debye.Slits.Setup.period
#print axioms Debye.Slits.Setup.massive
#print axioms Debye.Slits.Local.averaged

