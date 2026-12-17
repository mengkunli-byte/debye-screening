import DBTubeUpper
import DBPinRim

/-! The whole mesh-resolution heart used by the strip trace. -/
open Finset MeasureTheory Filter
open scoped Classical
noncomputable section
namespace Debye.Cross
open Grid Pins
variable {N r L h : ℕ} {d z bK C η : ℝ} {a : Cell} {D : Strip}

lemma central (ha : a ∈ unitZone (4*r)) (hh : h ≤ r*N) (b : Bool) :
    ∃ P : SquareBlock (side (4*r*N)) (2*h+1), ∀ i, i ∈ P.points ↔ meshRad b N a i ≤ h := by
  let y := rotate b a
  have hy : 84*r ≤ y.1 ∧ y.1 ≤ 112*r ∧ 84*r ≤ y.2 ∧ y.2 ≤ 112*r := by
    simp only [unitZone,mem_product,mem_Ico] at ha
    cases b <;> simp only [y,rotate,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have hi (i : ℕ) (h₁ : 84*r ≤ i) (h₂ : i ≤ 112*r) :
      h ≤ i*N ∧ i*N - h + (2*h+1) ≤ side (4*r*N) := by
    have h₃ := Nat.mul_le_mul_right N h₁
    have h₄ := Nat.mul_le_mul_right N h₂
    rw [mul_assoc] at h₃ h₄
    rw [side,mul_assoc 4]
    omega
  have hx := hi y.1 hy.1 hy.2.1
  have hy' := hi y.2 hy.2.2.1 hy.2.2.2
  refine ⟨⟨(y.1*N-h,y.2*N-h),hx.2,hy'.2⟩,?_⟩
  intro i
  rw [SquareBlock.inside]
  have hx' := hx.1
  have hz' := hy'.1
  cases b <;> simp only [y,meshRad,rotate,Bool.false_eq_true,ite_false,ite_true,
    lattice,max_le_iff,Nat.dist] at hx' hz' ⊢ <;> omega

lemma square_room (_hN : 0 < N) (hd : 1000 ≤ D.r)
    (hD : Eligible (unitZone (4*r)) η r L D) :
    r*N ≤ (200*2^L)*(2*(D.r*N/70)+1) := by
  have h₁ := Nat.mul_le_mul_right N ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^L)).mp
    (show r/2^L < D.r+1 by have := hD.1; omega)).le
  have h₂ : (D.r+1)*N ≤ 200*(2*(D.r*N/70)+1) := by
    have hq := Nat.mul_le_mul_right N hd
    rw [add_mul,one_mul]
    omega
  refine h₁.trans (le_trans ?_ (Nat.mul_le_mul_left (2^L) h₂) |>.trans_eq ?_)
  · exact le_of_eq (by ring)
  ring

theorem patch_limit (h : Grid.SLoss d z bK C) (hc : 0 ≤ C) (hd : 0 < d)
    (_hd1 : d < 1) (hz : 0 < z) :
    ∃ K : ℝ, 0 < K ∧ ∀ η : ℝ, 0 < η → ∀ L : ℕ,
      ∀ᶠ r in (atTop : Filter ℕ), ∀ᶠ N in (atTop : Filter ℕ), ∀ b : Bool,
        ∀ D : Strip, Eligible (unitZone (4*r)) η r L D →
        ∀ a ∈ unitZone (4*r), D.Inside η a →
        ∀ S : Finset (Site (side (4*r*N))), (∀ i ∈ S,70 * meshRad b N a i ≤ D.r*N) →
          (∫ x,(∑ i ∈ S,x i)^2 ∂(within (massive d z bK (4*r) N) (rimSites _ b N D)).law) ≤
            K*N^2*S.card := by
  obtain ⟨K,hk,hK⟩ := h.realChi hc hd hz
  refine ⟨2*K,by positivity,?_⟩
  intro η _ L
  filter_upwards [Cordon.pay_limit hk (200 * 2^L) (by positivity),
    eventually_ge_atTop (1000 * 2^L : ℕ),eventually_gt_atTop 0] with r hp hr hr'
  filter_upwards [eventually_ge_atTop (16:ℕ)] with N hn
  intro b D hD a ha ha' S hS
  have hN : 0 < N := by omega
  have hT : 0 < heat (4*r)*(mesh N)^2 := by
    have := heat_pos (show 0 < 4*r by omega)
    unfold mesh
    positivity
  have hd' : 1000 ≤ D.r := le_trans ((Nat.le_div_iff_mul_le (by positivity)).mpr hr) hD.1
  have hh : D.r*N/70 ≤ r*N := by have := Nat.mul_le_mul_right N hD.2.1; omega
  obtain ⟨P,hP⟩ := central ha hh b
  have hR (i) (hi : i ∈ P.points) : i ∈ rimSites _ b N D :=
    heart_in_rim hd' hN (by omega : 70 * (D.r*N/70) ≤ D.r*N) ha' ((hP i).mp hi)
  exact Cordon.chi_sub hK hk hd hz hn hT (hp N hN _ (square_room hN hd' hD) P.le) P _
    (filter_subset _ _) (fun _ he hx hy => mem_filter.mpr ⟨he,hR _ hx,hR _ hy⟩)
    (fun _=>add_zero _) rfl (fun _=>rfl) (fun i hi => (hP i).mpr (by have := hS i hi; omega))

#print axioms patch_limit
end Debye.Cross
