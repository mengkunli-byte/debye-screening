import DBPinFence

/-! Quantifying the gap between the two grid traces. -/
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace Debye.Cross
open Grid RealBox Pins

variable {m N r h o : ℕ} {B : RealBox (Site m)} {b : Bool}
  {z : Cell} {D : Strip} {η : ℝ}

lemma meshGap (N x y : ℕ) (hN : 0 < N) :
    (Nat.dist x (y*N):ℝ) ≤ |(axis 0 N x:ℝ) - y| * N + N ∧
    |(axis 0 N x:ℝ) - y| * N ≤ (Nat.dist x (y*N):ℝ) + N := by
  have h (u v : ℕ) : (Nat.dist u v:ℝ) = |(u:ℝ)-v| := by
    rcases le_total u v with h|h
    · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,abs_of_nonpos
        (sub_nonpos.mpr (by exact_mod_cast h)),neg_sub]
    rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h,abs_of_nonneg
      (sub_nonneg.mpr (by exact_mod_cast h))]
  rw [h]
  have hlo := axis_loc (x:=x) hN (Nat.zero_le _)
  have hu : (axis 0 N x:ℝ) * N ≤ x := by exact_mod_cast (by simpa using hlo.1 : axis 0 N x * N ≤ x)
  have hv : (x:ℝ) < (axis 0 N x:ℝ) * N + N := by
    exact_mod_cast (by simpa using hlo.2 : x < axis 0 N x*N+N)
  have he : |(axis 0 N x:ℝ)-y| * N = |(axis 0 N x:ℝ)*N - y*N| := by
    rw [← sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N)]
  rw [Nat.cast_mul,he]
  have hx : |(x:ℝ) - axis 0 N x*N| ≤ N := abs_le.mpr ⟨by linarith,by linarith⟩
  constructor
  · linarith [abs_sub_le (x:ℝ) ((axis 0 N x:ℝ)*N) ((y:ℝ)*N)]
  · rw [abs_sub_comm] at hx
    linarith [abs_sub_le ((axis 0 N x:ℝ)*N) (x:ℝ) ((y:ℝ)*N)]

lemma project_mesh (hN : 0 < N) (b : Bool) (z : Cell) (i : Site m) :
    (meshRad b N z i:ℝ) ≤ dist (project b N i) z * N + N ∧
    dist (project b N i) z * N ≤ (meshRad b N z i:ℝ) + N := by
  have hu := meshGap N (rotate b (lattice i)).1 z.1 hN
  have hv := meshGap N (rotate b (lattice i)).2 z.2 hN
  have he : project b N i = cellAt (0,0) N (rotate b (lattice i)) := by cases b <;> rfl
  rw [he,meshRad,dist,Nat.cast_max,max_mul_of_nonneg _ _ (Nat.cast_nonneg _)]
  constructor
  · rw [←max_add_add_right]
    exact max_le_max hu.1 hv.1
  · rw [←max_add_add_right]
    exact max_le_max hu.2 hv.2

lemma core_heart (hr : 1000 ≤ D.r) (hN : 0 < N) (hh : D.r*N ≤ 125*h)
    (hz : D.Inside η z) {i : Site m} (hi : D.Inside η (project b N i)) :
    i ∈ heart m b N z h := by
  have ha : dist (project b N i) z ≤ 6*D.r/1000 := by
    rcases hi with ⟨h₁,h₂,-⟩
    rcases hz with ⟨h₃,h₄,-⟩
    rw [abs_sub_comm] at h₃ h₄
    apply max_le
    · linarith [abs_sub_le ((project b N i).1:ℝ) (D.x:ℝ) (z.1:ℝ)]
    · linarith [abs_sub_le ((project b N i).2:ℝ) D.center (z.2:ℝ)]
  have h₁ := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) N)
  have h₂ : 1000*(N:ℝ) ≤ D.r*N :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (Nat.cast_nonneg _)
  have h₃ : (D.r:ℝ)*N ≤ 125*h := by exact_mod_cast hh
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  exact_mod_cast (show (meshRad b N z i:ℝ) < h by
    linarith [(project_mesh hN b z i).1,show (0:ℝ) < N by exact_mod_cast hN])

lemma heart_in_rim (hr : 1000 ≤ D.r) (hN : 0 < N) (ho : 70*o ≤ D.r*N)
    (hz : D.Inside η z) {i : Site m} (hi : meshRad b N z i ≤ o) :
    i ∈ rimSites m b N D := by
  have h₁ : (meshRad b N z i:ℝ) ≤ o := by exact_mod_cast hi
  have h₂ : 1000*(N:ℝ) ≤ D.r*N :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (Nat.cast_nonneg _)
  have h₃ : 70*(o:ℝ) ≤ D.r*N := by exact_mod_cast ho
  have h₄ : dist (project b N i) z ≤ (D.r:ℝ)/65 := by
    apply (mul_le_mul_iff_left₀ (show (0:ℝ)<N by exact_mod_cast hN)).mp
    linarith [(project_mesh hN b z i).2]
  have h₅ : (1000:ℝ) ≤ D.r := by exact_mod_cast hr
  obtain ⟨ha,hb⟩ := max_le_iff.mp h₄
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · linarith [hz.1,abs_sub_le ((project b N i).1:ℝ) z.1 D.x]
  · rw [abs_le]
    constructor <;> linarith [Int.floor_le D.center,Int.lt_floor_add_one D.center,
      (abs_le.mp hz.2.1).1,(abs_le.mp hz.2.1).2,(abs_le.mp hb).1,(abs_le.mp hb).2]

end Debye.Cross
