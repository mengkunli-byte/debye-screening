import DBRatioClearance
import DBRatioHistory
/-! Geometric assumptions for one local insertion, independent of the
particular sampling radius. No normalization or regularity hypothesis. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Slits
open Grid Grid.Poisson Pins
variable {n m N R : ℕ} {d A t : ℝ} {b : Wall} {H X : Finset (Site n)}
   {c i j : Site n} {P : SquareBlock n m} {B : RealBox (Site n)}

variable {U W : Finset (Site n)}

def region (c : Site n) (R : ℕ) : Finset (Site n) :=
  univ.filter (fun i => rangeOf c i ≤ R)

@[simp] lemma in_region : i ∈ region c R ↔ rangeOf c i ≤ R := by simp [region]

lemma subset_variance (h : B.Grounded) (hs : U⊆W) :
    (∫ x,(∑ i∈U,x i)^2 ∂B.law) ≤ ∫ x,(∑ i∈W,x i)^2 ∂B.law := by
  let a (S : Finset (Site n)) (i : Site n) : ℝ := if i∈S then 1 else 0
  have hm (S : Finset (Site n)) : (fun x : Heights n => ∑ i∈S,x i) = fieldSum (a S) := by
    funext x
    simp [fieldSum,a]
  simp_rw [show ∀ x : Heights n,(∑ i∈U,x i)=fieldSum (a U) x from congrFun (hm U),
    show ∀ x : Heights n,(∑ i∈W,x i)=fieldSum (a W) x from congrFun (hm W)]
  rw [signed_variance h,signed_variance h]
  have := B.prob h
  have he (i) : a U i ≤ a W i := by
    by_cases hi : i∈U
    · simp [a,hi,hs hi]
    simp [a,hi]
    split <;> norm_num
  have hn (S i) : 0 ≤ a S i := by unfold a;split <;> norm_num
  exact sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
    mul_le_mul_of_nonneg_right (mul_le_mul (he i) (he j) (hn _ _) (hn _ _))
      ((B.assoc h).fieldCov_nonneg (B.coord_L2 h) i j)))

structure Local (B : RealBox (Site n)) (H X : Finset (Site n)) (c : Site n) (N ℓ : ℕ)
    (d bK M Z V t A : ℝ) (b : Wall) : Prop where
  pos : 0 < d
  small : d < 1
  unit : 0 < N
  mass : 0 ≤ t
  mass_cap : t*(N:ℝ)^2 ≤ M
  act : 0 ≤ A
  strength : 0 ≤ Z
  act_cap : A*(N:ℝ)^2 ≤ Z * amplitude d bK (N:ℝ)⁻¹
  xl : 5*N ≤ c.1.val
  xr : c.1.val+5*N < n
  yl : 5*N ≤ c.2.val
  yr : c.2.val+5*N < n
  pins : ∀ i∈X,rangeOf c i ≤ N
  lines : ∃ L T : Finset ℕ,L.card + T.card ≤ ℓ ∧
    ∀ i∈H∪X,rangeOf c i ≤ 4*N → i.1.val∈L ∨ i.2.val∈T
  focus : Focus B (box n d A t b) (region c (4*N))
  chi : (∫ x,(∑ i∈region c (4*N),x i)^2 ∂(ground B H).law) ≤ V*(N:ℝ)^4

namespace Local
variable {V M Z bK : ℝ} {ℓ : ℕ}
  (u : Local B H X c N ℓ d bK M Z V t A b)
include u

lemma block (hu : 3*N ≤ R) (hv : R ≤ 4*N) :
    ∃ P : SquareBlock n (2*R+1),RingBox P c R N := by
  have hn := u.unit
  have h₁ := u.xl
  have h₂ := u.xr
  have h₃ := u.yl
  have h₄ := u.yr
  let P : SquareBlock n (2*R+1) :=
    ⟨(c.1.val-R,c.2.val-R), by dsimp;omega,by dsimp;omega⟩
  refine ⟨P,by dsimp [P];omega,by dsimp [P];omega,rfl,hn,hu,hv,?_⟩
  intro i hi
  rw [P.inside] at hi
  dsimp [P] at hi
  unfold groundedEnds
  split_ifs <;> omega

lemma levels (hp : RingBox P c R N) : Data d bK M Z N t A m :=
  ⟨u.pos,u.small,by exact_mod_cast u.unit,by
    have h : N ≤ m := by rw [hp.width];have := hp.small; omega
    exact_mod_cast h,
    by exact_mod_cast hp.diameter,u.mass,u.mass_cap,u.act,u.strength,u.act_cap⟩

omit u in
lemma subset (hp : RingBox P c R N) : P.points⊆region c (4*N) :=
  fun _ hi => in_region.mpr ((hp.mem.mp hi).trans hp.large)

lemma cover (hp : RingBox P c R N) :
    ∃ L : Finset (Fin m), L.card ≤ ℓ ∧ Covers P L H (P.points\X) := by
  obtain ⟨L,T,ht,hl⟩ := u.lines
  let pull (a : ℕ) (U : Finset ℕ) : Finset (Fin m) :=
    univ.filter (fun i => a+i.val ∈ U)
  have card (a : ℕ) (U : Finset ℕ) : (pull a U).card ≤ U.card :=
    card_le_card_of_injOn (fun i : Fin m => a+i.val)
      (fun i hi => (mem_filter.mp hi).2)
      (fun _ _ _ _ he => Fin.ext (Nat.add_left_cancel he))
  refine ⟨pull P.lo.1 L ∪ pull P.lo.2 T,
    (card_union_le _ _).trans ((Nat.add_le_add (card _ _) (card _ _)).trans ht),?_⟩
  intro i hi
  have hm : P.put i ∈ P.points := mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hux : P.put i ∈ H∪X := by
    rw [mem_union]
    exact hi.elim (fun h => Or.inr (Classical.byContradiction fun hn => h (mem_sdiff.mpr ⟨hm,hn⟩))) Or.inl
  rcases hl _ hux ((hp.mem.mp hm).trans hp.large) with hx|hy
  · exact Or.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,hx⟩)))
  · exact Or.inr (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,hy⟩)))

omit u in
theorem bill {Q : Vessel (Site n)} (w : Local Q.B H X c N ℓ d bK M Z V t A b)
    (hh : H.Nonempty) (hp : RingBox P c R N) :
    ∃ D : ℝ,0 < D ∧ D ≤ Q.amount (H ∪ X) / Q.amount H ∧
      CoordLip (fun i => price d bK M Z V ℓ * rim P.points N i)
        (Pins.charge Q.B H P.points X D) := by
  obtain ⟨_,hL,hs⟩ := w.cover hp
  exact hp.bill (w.levels hp) hs hL Q (w.focus.mono (subset hp)) hh
    ((subset_variance (ground_grounded _ _ (Q.interior H hh)) (subset hp)).trans w.chi) w.pins

end Local
end Debye.Slits
