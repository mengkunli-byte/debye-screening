import DBTubeFinal
import DBRatioSubBox

/-! Patch comparison on the complete box and the live square of an
isolated strip. All constants are common to all strip aspect ratios,
and the minimum sufficiently large radius may depend on the level. -/
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical
namespace Debye.Cross.Cordon
open Grid
variable {r J N n k : ℕ} {D : Strip} {η d z bK C K : ℝ}

def half (D : Strip) := D.r / 100 + 1

lemma half_bound : (D.r:ℝ)/100 ≤ half D ∧ (half D:ℝ) ≤ (D.r:ℝ)/100 + 1 := by
  have h₁ : (D.r:ℝ) ≤ 100 * (half D:ℝ) := by exact_mod_cast (show D.r ≤ 100 * half D by unfold half; omega)
  have h₂ : 100 * (half D:ℝ) ≤ D.r + 100 := by
    exact_mod_cast (show 100 * half D ≤ D.r + 100 by unfold half; omega)
  constructor <;> linarith

lemma strip_near (hd : 2000 ≤ D.r) {x u y : Cell}
    (hx : D.Inside η x) (hu : D.Inside η u) (hy : localTo 6 x y) :
    localTo (half D) u y := by
  have hd' : (2000:ℝ) ≤ D.r := by exact_mod_cast hd
  have hh := (half_bound (D:=D)).1
  obtain ⟨ha,hb⟩ := abs_le.mp hx.1
  obtain ⟨hc,hd⟩ := abs_le.mp hx.2.1
  obtain ⟨he,hf⟩ := abs_le.mp hu.1
  obtain ⟨hg,hh'⟩ := abs_le.mp hu.2.1
  have h₁ : (x.1:ℝ) ≤ y.1+6 := by exact_mod_cast hy.1
  have h₂ : (y.1:ℝ) ≤ x.1+6 := by exact_mod_cast hy.2.1
  have h₃ : (x.2:ℝ) ≤ y.2+6 := by exact_mod_cast hy.2.2.1
  have h₄ : (y.2:ℝ) ≤ x.2+6 := by exact_mod_cast hy.2.2.2
  have : (u.1:ℝ) ≤ y.1+(half D:ℝ) ∧ (y.1:ℝ) ≤ u.1+(half D:ℝ) ∧
      (u.2:ℝ) ≤ y.2+(half D:ℝ) ∧ (y.2:ℝ) ≤ u.2+(half D:ℝ) := by
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  unfold localTo
  exact_mod_cast this

lemma strip_closed (hd : 2000 ≤ D.r) {u y : Cell}
    (hu : D.Inside η u) (hy : localTo (half D) u y) : D.rim y := by
  have hd' : (2000:ℝ) ≤ D.r := by exact_mod_cast hd
  have hh := (half_bound (D:=D)).2
  obtain ⟨he,hf⟩ := abs_le.mp hu.1
  obtain ⟨hg,hh'⟩ := abs_le.mp hu.2.1
  have h₁ : (u.1:ℝ) ≤ y.1+(half D:ℝ) := by exact_mod_cast hy.1
  have h₂ : (y.1:ℝ) ≤ u.1+(half D:ℝ) := by exact_mod_cast hy.2.1
  have h₃ : (u.2:ℝ) ≤ y.2+(half D:ℝ) := by exact_mod_cast hy.2.2.1
  have h₄ : (y.2:ℝ) ≤ u.2+(half D:ℝ) := by exact_mod_cast hy.2.2.2
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith [Int.floor_le D.center,Int.lt_floor_add_one D.center]

lemma fit_axis {w i u : ℕ} (hu : w ≤ u) (hN : 0 < N) :
    (u-w)*N ≤ i ∧ i < (u-w)*N + (2*w+1)*N ↔ u ≤ i/N+w ∧ i/N ≤ u+w := by
  rw [← add_mul,← Nat.le_div_iff_mul_le hN,← Nat.div_lt_iff_lt_mul hN]
  omega

lemma fit (b : Bool) {u : Cell} (hr : 0 < r) (hn : 0 < N)
    (hu : u ∈ unitZone (4*r)) (h : D.r ≤ r) :
    ∃ P : SquareBlock (Cross.side (4*r*N)) ((2 * half D+1)*N),
      ∀ i, i ∈ P.points ↔ localTo (half D) u (project b N i) := by
  simp only [unitZone,mem_product,mem_Ico] at hu
  have hh : half D ≤ r := by unfold half; omega
  let v := rotate b u
  have hv : half D ≤ v.1 ∧ v.1 + half D+1 ≤ 48*(4*r) ∧
      half D ≤ v.2 ∧ v.2 + half D+1 ≤ 48*(4*r) := by
    cases b <;> simp only [v,rotate,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have hi (j : ℕ) (hj : half D ≤ j) (he : j + half D+1 ≤ 48*(4*r)) :
      (j-half D)*N + (2*half D+1)*N ≤ Cross.side (4*r*N) := by
    rw [← add_mul,Cross.side,←mul_assoc]
    exact (Nat.mul_le_mul_right _ (show j - half D + (2*half D+1) ≤ 48*(4*r) by omega)).trans
      (Nat.le_succ _)
  refine ⟨⟨((v.1-half D)*N,(v.2-half D)*N),hi _ hv.1 hv.2.1,hi _ hv.2.2.1 hv.2.2.2⟩,?_⟩
  intro i
  rw [SquareBlock.inside]
  dsimp only
  rw [← and_assoc,fit_axis hv.1 hn, fit_axis hv.2.2.1 hn]
  cases b <;> simp [v,project,localTo,rotate,cellAt,axis,and_assoc,and_comm,and_left_comm]

theorem strip_box (b : Bool) (hn : 0 < N) (hr : 0 < r)
    (hD : Eligible (unitZone (4*r)) η r J D) (hd : 2000 ≤ D.r) :
    ∃ P : SquareBlock (Cross.side (4*r*N)) ((2 * half D+1)*N),
      (∀ I ⊆ stripCells (Cross.side (4*r*N)) b N η D, patches _ b N I ⊆ P.points) ∧
      (∀ i ∈ P.points, D.rim (project b N i)) := by
  obtain ⟨_,h,u,hu,h'⟩ := hD
  obtain ⟨P,hP⟩ := fit b (D:=D) hr hn hu h
  refine ⟨P,?_,fun i hi => strip_closed hd h' ((hP i).mp hi)⟩
  intro I hI i hi
  obtain ⟨x,hx,hi⟩ := mem_biUnion.mp hi
  exact (hP i).mpr (strip_near hd (mem_filter.mp (hI hx)).2 h' (mem_filter.mp hi).2)

end Debye.Cross.Cordon
