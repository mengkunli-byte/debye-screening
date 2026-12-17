import DBPinPool
import DBRatioDistance

/-! Two families of separated deterministic pools. The square of each
carrier is wholly in the mesh, including the horizontal observed row. -/
open Finset
noncomputable section
namespace Debye.Grid
open Slits
variable {n N R a k:ℕ}

def Pool.eye (P : Pool n N k) (i : Fin k) : Site n := (P.box i).put (P.row,P.row)

structure Garden (c : Site n) (N R a:ℕ) where
  pool : Pool n N ((R/20)^2)
  sep : ∀ i j,i≠j → 20*N ≤ rangeOf (pool.eye i) (pool.eye j)
  sites : ∀ i, ∀ x ∈ pool.seen i, rangeOf (pool.eye i) x ≤ N ∧ x.2=(pool.eye i).2
  loc : ∀ i, c.1.val+a ≤ (pool.eye i).1.val ∧ (pool.eye i).1.val < c.1.val+a+R*N ∧
           c.2.val ≤ (pool.eye i).2.val ∧ (pool.eye i).2.val < c.2.val+R*N

namespace Garden
variable {c : Site n}

lemma range (P : Garden c N R a) (i : Fin ((R/20)^2)) :
    a ≤ rangeOf c (P.pool.eye i) ∧ rangeOf c (P.pool.eye i) ≤ a+R*N := by
  obtain ⟨hx,hx',hy,hy'⟩ := P.loc i
  unfold rangeOf Nat.dist
  omega

lemma apart (P:Garden c N R 0) (U:Garden c N R (4*R*N))
    (i j : Fin ((R/20)^2)) : 2*R*N ≤ rangeOf (P.pool.eye i) (U.pool.eye j) := by
  have hx := (P.loc i).2.1
  have hy := (U.loc j).1
  have ht : 4*R*N = 4*(R*N) := mul_assoc _ _ _
  rw [mul_assoc]
  apply le_trans _ (le_max_left _ _)
  unfold Nat.dist
  omega

private lemma lattice_size (b : ℕ) (i : Fin (R/20)) :
    b+20*N*i.val+N ≤ b+R*N := by
  have h₁ : 20*(i.val+1) ≤ R := by omega
  have h₂ := Nat.mul_le_mul_right N h₁
  rw [show 20*(i.val+1)*N = 20*N*i.val+20*N by ring] at h₂
  omega

private lemma lattice_gap (b : ℕ) (i j : Fin (R/20)) (h : i ≠ j) :
    20*N ≤ Nat.dist (b+20*N*i.val) (b+20*N*j.val) := by
  have hi : i.val ≠ j.val := fun he => h (Fin.ext he)
  rcases lt_or_gt_of_ne hi with h|h
  · have ht := Nat.mul_le_mul_left (20*N) h
    rw [Nat.mul_succ] at ht
    unfold Nat.dist
    omega
  · have ht := Nat.mul_le_mul_left (20*N) h
    rw [Nat.mul_succ] at ht
    unfold Nat.dist
    omega

theorem exist (c : Site n) {N R a:ℕ} (hN:0<N) (hR:10000≤R)
    (hx:c.1.val+a+R*N ≤ n) (hy:c.2.val+R*N ≤ n) : Nonempty (Garden c N R a) := by
  let r := (R/20)^2
  let g : Fin r ≃ Site (R/20) := Fintype.equivOfCardEq (by simp [r,sq])
  let Q (i : Fin r) : SquareBlock n N :=
    ⟨(c.1.val+a+20*N*(g i).1.val,c.2.val+20*N*(g i).2.val),
      (lattice_size _ _).trans hx,(lattice_size _ _).trans hy⟩
  have hd (i j:Fin r) (he : i ≠ j) :
      20*N ≤ max (Nat.dist (Q i).lo.1 (Q j).lo.1) (Nat.dist (Q i).lo.2 (Q j).lo.2) := by
    by_cases hx' : (g i).1 = (g j).1
    · have hy' : (g i).2 ≠ (g j).2 := fun hb => he (g.injective (Prod.ext hx' hb))
      exact le_max_of_le_right (lattice_gap _ _ _ hy')
    · exact le_max_of_le_left (lattice_gap _ _ _ hx')
  have he (i j:Fin r) (hn:i ≠ j) : Disjoint (Q i).points (Q j).points := by
    apply disjoint_left.mpr
    intro z h₁ h₂
    have h₃ := hd i j hn
    rw [SquareBlock.inside] at h₁ h₂
    unfold Nat.dist at h₃
    omega
  let P : Pool n N r := ⟨Q,⟨0,hN⟩,pow_pos (by omega : 0 < R/20) 2,he⟩
  have hx' (i : Fin r) : (P.eye i).1.val = (Q i).lo.1 := Nat.add_zero _
  have hy' (i : Fin r) : (P.eye i).2.val = (Q i).lo.2 := Nat.add_zero _
  refine ⟨⟨P,?_,?_,?_⟩⟩
  · intro i j hh
    rw [rangeOf,hx',hx',hy',hy']
    exact hd _ _ hh
  · intro i x hh
    obtain ⟨j,_,rfl⟩ := mem_image.mp hh
    refine ⟨?_,rfl⟩
    rw [rangeOf,hx',hy']
    change max (Nat.dist (Q i).lo.1 ((Q i).lo.1+j.val))
      (Nat.dist (Q i).lo.2 ((Q i).lo.2+0)) ≤ N
    unfold Nat.dist
    omega
  · intro i
    rw [hx',hy']
    exact ⟨Nat.le_add_right _ _,lt_of_lt_of_le (Nat.lt_add_of_pos_right hN)
      (lattice_size _ _),Nat.le_add_right _ _,lt_of_lt_of_le (Nat.lt_add_of_pos_right hN)
        (lattice_size _ _)⟩

end Garden
end Debye.Grid
