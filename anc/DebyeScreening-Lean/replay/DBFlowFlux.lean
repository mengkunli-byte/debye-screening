import DBOnUniform
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
/-! # The exact square-edge Coulomb current
The integrated radial unit current has divergence 2π times a point mass.
A pointwise flux estimate with leading coefficient one lets us reuse the
same square-shell calculation as for the logarithmic capacitors. -/
open Real Finset
noncomputable section
namespace Debye.Flow

def flux (x y : ℝ) :=
  arctan ((y+1/2)/(x+1/2)) - arctan ((y-1/2)/(x+1/2))

def side (x : ℝ) := if x < 0 then (-1:ℝ) else 1

lemma reciprocal (u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    arctan (v/u)+arctan (u/v) = π/2 * side u * side v := by
  rw [← inv_div v u]
  rcases lt_or_gt_of_ne hu with hu|hu <;> rcases lt_or_gt_of_ne hv with hv|hv
  · rw [arctan_inv_of_pos (div_pos_of_neg_of_neg hv hu)]
    simp [side,hu,hv]
  · rw [arctan_inv_of_neg (div_neg_of_pos_of_neg hv hu)]
    simp [side,hu,not_lt_of_ge hv.le]
  · rw [arctan_inv_of_neg (div_neg_of_neg_of_pos hv hu)]
    simp [side,hv,not_lt_of_ge hu.le]
  · rw [arctan_inv_of_pos (div_pos hv hu)]
    simp [side,not_lt_of_ge hu.le,not_lt_of_ge hv.le]

lemma flux_div {x y : ℝ} (xp : x+1/2 ≠ 0) (xm : x-1/2 ≠ 0)
    (yp : y+1/2 ≠ 0) (ym : y-1/2 ≠ 0) :
    (flux x y-flux (x-1) y)+(flux y x-flux (y-1) x) =
      π/2*(side (x+1/2)-side (x-1/2))*(side (y+1/2)-side (y-1/2)) := by
  simp only [flux,show x-1+1/2 = x-1/2 by ring,show y-1+1/2 = y-1/2 by ring]
  linarith only [reciprocal _ _ xp yp, reciprocal _ _ xm yp,
    reciprocal _ _ xp ym, reciprocal _ _ xm ym]

lemma halves (i j : ℕ) : ((i:ℝ)-j+1/2 ≠ 0) ∧ ((i:ℝ)-j-1/2 ≠ 0) ∧
    side ((i:ℝ)-j+1/2)-side ((i:ℝ)-j-1/2) = if i=j then 2 else 0 := by
  rcases lt_trichotomy i j with hi|rfl|hi
  · have ht : (i:ℝ)+1 ≤ j := by exact_mod_cast hi
    have hp : (i:ℝ)-j+1/2 < 0 := by linarith
    have hm : (i:ℝ)-j-1/2 < 0 := by linarith
    exact ⟨hp.ne,hm.ne,by simp only [side, ite_eq_left hp, ite_eq_left hm, ite_eq_right hi.ne, sub_self]⟩
  · norm_num [side]
  · have ht : (j:ℝ)+1 ≤ i := by exact_mod_cast hi
    have hp : 0 < (i:ℝ)-j+1/2 := by linarith
    have hm : 0 < (i:ℝ)-j-1/2 := by linarith
    exact ⟨hp.ne',hm.ne',by simp only [side,ite_eq_right (not_lt_of_ge hp.le),ite_eq_right (not_lt_of_ge hm.le),ite_eq_right hi.ne', sub_self]⟩

lemma flux_div_grid (u v i j : ℕ) :
    let x := (i:ℝ)-u
    let y := (j:ℝ)-v
    (flux x y-flux (x-1) y)+(flux y x-flux (y-1) x) =
      if i=u ∧ j=v then 2*π else 0 := by
  obtain ⟨xp,xm,hx⟩ := halves i u
  obtain ⟨yp,ym,hy⟩ := halves j v
  dsimp only
  rw [flux_div xp xm yp ym,hx,hy]
  split_ifs <;> first | ring1 | tauto

lemma flux_eval {x y : ℝ} (h : x+1/2 ≠ 0) :
    ∃ t, |t-y| ≤ 1/2 ∧ flux x y = (x+1/2)/((x+1/2)^2+t^2) := by
  let f := fun t : ℝ => arctan (t/(x+1/2))
  let f' := fun t : ℝ => (x+1/2)/((x+1/2)^2+t^2)
  have hf (t) : HasDerivAt f (f' t) t := by
    convert ((hasDerivAt_id' t).div_const (x+1/2)).arctan using 1
    unfold f'
    generalize hu : x+1/2 = u at *
    field_simp
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope f f'
    (show y-1/2 < y+1/2 by linarith) (continuous_iff_continuousAt.mpr
      (fun t => (hf t).continuousAt)).continuousOn (fun t _ => hf t)
  rw [show y+1/2-(y-1/2)=1 by ring,div_one] at ht'
  exact ⟨t,abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩,ht'.symm⟩

lemma close_sq {x y : ℝ} (hx : x = 0 ∨ 1 ≤ x) (hy : 0 ≤ y) (h : x ≤ y+1/2) :
    x^2 ≤ 4*y^2 ∧ x^2-y^2 ≤ x := by
  have hp : 0 ≤ x := by rcases hx with h|h <;> linarith
  have hl : x ≤ 2*y := by rcases hx with h|h <;> linarith
  constructor
  · nlinarith [pow_le_pow_left₀ hp hl 2]
  · nlinarith [mul_le_mul_of_nonneg_left h hp,sq_nonneg (x-y)]

lemma near_price {x y u w : ℝ}
    (hx : x = 0 ∨ 1 ≤ x) (hy : y = 0 ∨ 1 ≤ y)
    (hu : 0 < u) (hw : 0 ≤ w)
    (h₁ : x ≤ u+1/2) (h₂ : u ≤ x+1/2) (h₃ : y ≤ w+1/2)
    (hA : 1 ≤ x^2+y^2) :
    u/(u^2+w^2) ≤ (x+8)/(x^2+y^2) := by
  obtain ⟨hu₁,hu₂⟩ := close_sq hx hu.le h₁
  obtain ⟨hw₁,hw₂⟩ := close_sq hy hw h₃
  have hp : 0 ≤ x := by rcases hx with h|h <;> linarith
  have hxy : (x+1/2)*(x+y) ≤ 15/8*(x^2+y^2) := by
    rcases hx with hx|hx
    · rcases hy with hy|hy <;> nlinarith
    · have hy' : 0 ≤ y := by rcases hy with h|h <;> linarith
      nlinarith [sq_nonneg (x-2*y),mul_nonneg (sub_nonneg.mpr hx) (add_nonneg hp hy')]
  have hde : x^2+y^2 ≤ u^2+w^2+(x+y) := by linarith
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  linarith [mul_le_mul_of_nonneg_left hde (show 0 ≤ x+1/2 by positivity),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ x^2+y^2 by linarith)]

lemma unit_gap (k : ℕ) : (k:ℝ)=0 ∨ 1 ≤ (k:ℝ) := by
  rcases Nat.eq_zero_or_pos k with h|h
  · exact Or.inl (by simp [h])
  · right; exact_mod_cast h

lemma flux_bound {s t : ℝ} {x y : ℕ}
    (hs : |s| = (x:ℝ)) (ht : |t| = (y:ℝ))
    (hA : 1 ≤ (x:ℝ)^2+(y:ℝ)^2) (h : s+1/2 ≠ 0) :
    (flux s t)^2 ≤ (((x:ℝ)+8)/Shell.radiusSq x y)^2 := by
  obtain ⟨v,hv,hf⟩ := flux_eval (y:=t) h
  have h₁ : (x:ℝ) ≤ |s+1/2| + 1/2 := by
    rw [← hs]
    have hh := abs_add_le (s+1/2) (-(1/2))
    rwa [add_neg_cancel_right,abs_neg,abs_of_pos (show (0:ℝ)<1/2 by norm_num)] at hh
  have h₂ : |s+1/2| ≤ (x:ℝ) + 1/2 := by
    rw [← hs]
    linarith [abs_add_le s (1/2), abs_of_pos (show (0:ℝ)<1/2 by norm_num)]
  have h₃ : (y:ℝ) ≤ |v|+1/2 := by
    rw [← ht]
    have hh := abs_add_le v (-(v-t))
    rw [show v+ -(v-t) = t by ring,abs_neg] at hh
    exact hh.trans (by gcongr)
  have hc := near_price (unit_gap x) (unit_gap y) (abs_pos.mpr h) (abs_nonneg v) h₁ h₂ h₃ hA
  rw [sq_abs,sq_abs] at hc
  rw [hf,← sq_abs,abs_div,abs_of_nonneg (by positivity : 0 ≤ (s+1/2)^2+v^2),
    Shell.radiusSq,max_eq_right hA]
  exact pow_le_pow_left₀ (by positivity) hc 2

lemma abs_gap (i j : ℕ) : |(i:ℝ)-j| = (Nat.dist j i:ℝ) := by
  rcases le_total i j with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)),Nat.dist,
      Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,neg_sub]
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)),Nat.dist,
      Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]

open Grid Shell

variable {n : ℕ}

def horiz (x y : Site n) : ℝ :=
  flux ((y.1.val:ℝ) - x.1.val) ((y.2.val:ℝ) - x.2.val)
def vert (x y : Site n) : ℝ :=
  flux ((y.2.val:ℝ) - x.2.val) ((y.1.val:ℝ) - x.1.val)

lemma at_pole : 2 * (flux 0 0)^2 ≤ 8 := by
  obtain ⟨v,_,hv⟩ := flux_eval (y:=0) (show (0:ℝ)+1/2 ≠ 0 by norm_num)
  rw [hv]
  have hp : 0 < ((0:ℝ)+1/2)^2 + v^2 := by positivity
  have hl : ((0:ℝ)+1/2)/((0+1/2)^2+v^2) ≤ 2 := by
    rw [div_le_iff₀ hp]; nlinarith [sq_nonneg v]
  nlinarith [pow_le_pow_left₀ (by positivity) hl 2]

lemma sq_price (x y : Site (n+1)) :
    (horiz x y)^2 + (vert x y)^2 ≤ toll x y n + if x=y then 8 else 0 := by
  by_cases he : x=y
  · subst y
    simp only [horiz,vert,sub_self,ite_true, ← two_mul]
    exact le_add_of_nonneg_of_le (toll_nonneg _ _ _) at_pole
  have hr : 0 < radius x y ∧ radius x y ≤ n := by
    simp only [radius,xgap,ygap,Nat.dist]
    have : x.1.val ≠ y.1.val ∨ x.2.val ≠ y.2.val := by
      by_contra! ht; exact he (Prod.ext (Fin.ext ht.1) (Fin.ext ht.2))
    omega
  have hu : 1 ≤ (radius x y:ℝ) := by exact_mod_cast hr.1
  have ha : 1 ≤ (xgap x y:ℝ)^2+(ygap x y:ℝ)^2 := by nlinarith [basic_bound hr.1]
  have hx : |(y.1.val:ℝ)-x.1.val| = (xgap x y:ℝ) := abs_gap _ _
  have hy : |(y.2.val:ℝ)-x.2.val| = (ygap x y:ℝ) := abs_gap _ _
  rw [ite_eq_right he,add_zero]
  refine le_trans ?_ (pair_price n x y)
  simp only [costAt,ite_eq_left hr]
  refine add_le_add (flux_bound hx hy ha (halves _ _).1) ?_
  rw [show radiusSq (xgap x y) (ygap x y) = radiusSq (ygap x y) (xgap x y) by
    simp [radiusSq,add_comm]]
  exact flux_bound hy hx (by rwa [add_comm]) (halves _ _).1

theorem total_price (hn : 0 < n) (x : Site (n+1)) :
    ∑ y, ((horiz x y)^2 + (vert x y)^2) ≤ 2*π*Real.log n + 7008 := by
  apply (sum_le_sum (s:=univ) (fun y _ => sq_price x y)).trans
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _)]
  linarith only [cube_price hn x]

end Debye.Flow
