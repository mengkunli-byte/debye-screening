import DBPinGarden
import DBPinRing
import DBPinDraw
import DBRatioSite

/-! The pin plan and both deterministic overlap bounds on the mesh. -/
open Finset
noncomputable section
namespace Debye.Grid.Garden
open Slits Pins
variable {n N R a h : ℕ} {B : ℝ} {c:Site n}

lemma sample_pos (hR : 10000 ≤ R) : 1 ≤ Nat.sqrt R :=
  Nat.sqrt_pos.mpr (by omega)

private lemma pool_size (hR : 10000 ≤ R) :
    R^2 ≤ 625 * (R/20)^2 ∧ 16*R ≤ (R/20)^2 := by
  have ha := Nat.pow_le_pow_left (show R ≤ 25 * (R/20) by omega) 2
  rw [mul_pow] at ha
  have hb := Nat.mul_le_mul_right R hR
  rw [←sq] at hb
  exact ⟨ha,by omega⟩

lemma sample_size (hR : 10000 ≤ R) : (2*Nat.sqrt R)^2 ≤ (R/20)^2 := by
  rw [mul_pow, sq (Nat.sqrt R)]
  have := (pool_size hR).2
  have := Nat.sqrt_le R
  omega

lemma slots (hR:10000 ≤ R) : Nat.sqrt R < (R/20)^2 := by
  have := (pool_size hR).2
  have h := Nat.sqrt_le R
  nlinarith

private lemma allowance (hR : 10000 ≤ R) (hB:0≤B) :
    B ≤ (↑((R/20)^2 - Nat.sqrt R:ℕ):ℝ) * (10000*B/(R:ℝ)^2) := by
  have ha : R^2 ≤ 10000*((R/20)^2 - Nat.sqrt R) := by
    obtain ⟨hu,hv⟩ := pool_size hR
    have ht : Nat.sqrt R ≤ R := by nlinarith [Nat.sqrt_le R]
    omega
  have hb : (R:ℝ)^2 ≤ 10000 * (↑((R/20)^2 - Nat.sqrt R:ℕ):ℝ) := by exact_mod_cast ha
  have hRp : 0 < (R:ℝ) := by exact_mod_cast (show 0<R by omega)
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hb hB]

lemma anchor_charge (g:Garden c N R a) (hN:0<N) (hB:0≤B) (p:Site n) :
    (∑i,allow (g.pool.eye i) N B p) ≤ B := by
  by_cases hi : ∃i,rangeOf (g.pool.eye i) p ≤ 6*N
  · obtain ⟨i,hi⟩ := hi
    rw [sum_eq_single_of_mem i (mem_univ _) ?_]
    · exact allow_le _ _ _ hB
    intro j _ h
    apply allow_out
    have ht := g.sep _ _ h
    rw [range_le] at hi
    unfold rangeOf Nat.dist at *
    omega
  · rw [sum_eq_zero (fun i _ => allow_out _ _ _ _ (lt_of_not_ge (fun h=>hi ⟨i,h⟩)))]
    exact hB

lemma contour_charge (Q:RingCover c N R h) (hB:0≤B) (p:Site n) :
    (∑ j, invoice (fun y:Q.centres j => y.val) N B p) ≤ 169 * B := by
  have hc (j:Fin R) :
      invoice (fun y:Q.centres j => y.val) N B p =
      (((Q.centres j).filter (fun y => rangeOf y p ≤ 6*N)).card:ℝ)*B := by
    unfold invoice
    rw [sum_coe_sort (Q.centres j) (fun y => allow y N B p)]
    simp only [allow,←sum_filter,sum_const,nsmul_eq_mul]
  simp_rw [hc]
  rw [←sum_mul,←Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Q.overlap p) hB

def toPlan (g:Garden c N R a) (Q:RingCover c N R h)
    (hN:0<N) (hR:10000≤R) (hB:0≤B) :
    Plan ((R/20)^2) (Fin R) (Site n) (Nat.sqrt R) (10000*B) (R:ℝ) where
  slots := slots hR
  anchor i := allow (g.pool.eye i) N B
  contour j := invoice (fun y:Q.centres j=>y.val) N B
  pos _ _ := allow_nn _ _ hB _
  pos' _ _ := sum_nonneg fun _ _ => allow_nn _ _ hB _
  overlap p := (g.anchor_charge hN hB p).trans (allowance hR hB)
  density p := by
    refine (contour_charge Q hB p).trans ?_
    have hRp : 0 < (R:ℝ) := by exact_mod_cast (show 0<R by omega)
    rw [Fintype.card_fin,←mul_div_assoc,
      show (R:ℝ)*(10000*B*R)=10000*B*(R:ℝ)^2 by ring,
      mul_div_cancel_right₀ _ (by positivity)]
    linarith

theorem patch_out (g:Garden c N R a) (Q:RingCover c N R h)
    (hN:0<N) (hR:10000≤R) (hB:0≤B)
    (ha:a ≤ 4*R*N) (hh:h ≤ 11*R*N) (p:Site n) (hp:13*R*N < rangeOf c p)
    (i:ℕ) (ω:Pins.Sample ((R/20)^2) (Fin R)) : (g.toPlan Q hN hR hB).patch i ω p = 0 := by
  have hz (y:Site n) (hy:rangeOf c y ≤ 12*R*N) : allow y N B p = 0 := by
    refine allow_out _ _ _ _ ?_
    have hn := Nat.mul_le_mul_right N hR
    rw [range_le] at hy
    rw [mul_assoc] at hy hp
    unfold rangeOf Nat.dist at hp ⊢
    omega
  unfold Plan.patch
  split
  · apply hz
    apply (g.range _).2.trans
    rw [mul_assoc] at ha ⊢
    omega
  · apply sum_eq_zero
    intro y _
    apply hz
    rw [Q.onRing _ _ y.property]
    have hj := Nat.mul_le_mul_right N ω.2.isLt.le
    rw [mul_assoc] at hh ⊢
    omega

end Debye.Grid.Garden

#print axioms Debye.Grid.Garden.toPlan
#print axioms Debye.Grid.Garden.patch_out
