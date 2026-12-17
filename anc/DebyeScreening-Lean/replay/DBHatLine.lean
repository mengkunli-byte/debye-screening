import DBHatRamp
import DBProbe

/-! # Scalar finite-element basis with exact cell mass and smooth wall data -/
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
namespace Debye.Hat

def extra (b : Wall) : ℝ := if b = .D then 1 else 0

def running {n : ℕ} (b : Wall) (k : Fin (n+1)) : Prop := b = .D ∨ 0 < k.val ∧ k.val < n
instance {n : ℕ} (b : Wall) (k : Fin (n+1)) : Decidable (running b k) := by
  unfold running; infer_instance

structure Line (n : ℕ) (b : Wall) (L l : ℝ) where
  R : Ramp L
  hl : 0 < l
  A : ℝ
  B : ℝ
  hab : A < B
  width : B - A = (n + extra b) * l
  c : Fin (n+1) → ℝ
  space : ∀ i j, i < j → c i + l ≤ c j
  middle : ∀ i, running b i → A ≤ c i ∧ c i + l ≤ B ∧
    c i = A + (i.val - if b = .D then 0 else R.α)*l
  first : b ≠ .D → c 0 + l ≤ A
  last : b ≠ .D → B ≤ c (Fin.last n)
  range : ∀ i, A + (i.val - 1 : ℝ)*l ≤ c i ∧ c i ≤ A + i.val*l

namespace Line
variable {A B L l : ℝ} {n : ℕ} {b : Wall}

def make (R : Ramp L) (hl : 0 < l) (hab : A < B)
    (hw : B - A = (n + extra b) * l) (hn : 0 < n) : Line n b L l where
  R := R
  hl := hl
  A := A
  B := B
  hab := hab
  width := hw
  c i := if b = .D then A + i.val*l else if i.val = 0 then A-l
    else if i.val = n then B else A + (i.val-R.α)*l
  space := by
    intro i j h
    have h₁ : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
    have hn₁ : (j.val:ℝ) ≤ n := by exact_mod_cast (show j.val ≤ n by omega)
    have hm := mul_le_mul_of_nonneg_right h₁ hl.le
    split
    · linarith
    next hb =>
      simp only [ite_eq_right (show j.val ≠ 0 by omega),ite_eq_right (show i.val ≠ n by omega)]
      simp only [extra,ite_eq_right hb,add_zero] at hw
      have hα := mul_le_mul_of_nonneg_right R.hα.2 hl.le
      have hα' := mul_nonneg R.hα.1 hl.le
      have hi : 0 ≤ (i.val:ℝ)*l := by positivity
      have hu := mul_le_mul_of_nonneg_right hn₁ hl.le
      split <;> split <;> linarith
  middle := by
    intro i hi
    rcases hi with h|h
    · simp only [h,ite_true,sub_zero,and_true]
      simp only [extra,h,ite_true] at hw
      exact ⟨le_add_of_nonneg_right (by positivity),by
        have hm : (i.val:ℝ) ≤ n := by exact_mod_cast (show i.val ≤ n by omega)
        linarith [mul_le_mul_of_nonneg_right hm hl.le]⟩
    · have hi : (1:ℝ) ≤ i.val := by exact_mod_cast h.1
      have hi' : (i.val:ℝ)+1 ≤ n := by exact_mod_cast h.2
      by_cases hD : b = .D
      · simp only [hD,ite_true,sub_zero,and_true]
        simp only [extra,hD,ite_true] at hw
        exact ⟨le_add_of_nonneg_right (by positivity),by
          linarith [mul_le_mul_of_nonneg_right hi' hl.le]⟩
      · simp only [ite_eq_right hD,ite_eq_right h.1.ne',ite_eq_right h.2.ne,and_true]
        simp only [extra,ite_eq_right hD,add_zero] at hw
        exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (R.hα.2.trans hi)) hl.le),by
          linarith [mul_le_mul_of_nonneg_right hi' hl.le,mul_nonneg R.hα.1 hl.le]⟩
  first := by intro h; simp [h]
  last := by intro h; simp [h,hn.ne']
  range := by
    intro i
    by_cases hD : b = .D
    · simp only [hD,ite_true]
      constructor <;> linarith
    simp only [extra,ite_eq_right hD,add_zero] at hw
    simp only [ite_eq_right hD]
    split
    next hi => rw [hi,Nat.cast_zero]; constructor <;> linarith
    split
    next hi => rw [hi]; constructor <;> linarith
    constructor <;> linarith [mul_le_mul_of_nonneg_right R.hα.2 hl.le,mul_nonneg R.hα.1 hl.le]

variable (S : Line n b L l)

def front (i : Fin (n+1)) (x : ℝ) := S.R.f ((x-S.c i)/l)

def hat (i : Fin n) (x : ℝ) := S.front i.castSucc x - S.front i.succ x

lemma front_smooth (i : Fin (n+1)) : ContDiff ℝ ∞ (S.front i) :=
  S.R.smooth.comp ((contDiff_id.sub contDiff_const).div_const l)

lemma smooth (i : Fin n) : ContDiff ℝ ∞ (S.hat i) :=
  (S.front_smooth _).sub (S.front_smooth _)

lemma front_zero {i : Fin (n+1)} {x : ℝ} (h : x ≤ S.c i + S.R.gap*l) :
    S.front i x = 0 := S.R.left _ ((div_le_iff₀ S.hl).mpr (by linarith))

lemma front_one {i : Fin (n+1)} {x : ℝ} (h : S.c i + (1-S.R.gap)*l ≤ x) :
    S.front i x = 1 := S.R.right _ ((le_div_iff₀ S.hl).mpr (by linarith))

lemma front_deriv (i : Fin (n+1)) (x : ℝ) :
    deriv (S.front i) x = deriv S.R.f ((x-S.c i)/l)/l := by
  have h := (S.R.diff _).hasDerivAt.comp x
    (((hasDerivAt_id' x).sub_const (S.c i)).div_const l)
  simpa only [mul_one_div] using! h.deriv

lemma front_deriv_support {i : Fin (n+1)} {x : ℝ} (h : deriv (S.front i) x ≠ 0) :
    S.c i < x ∧ x < S.c i + l := by
  rw [S.front_deriv] at h
  have hp := S.R.slope_lt (left_ne_zero_of_mul (show
    deriv S.R.f ((x-S.c i)/l)*l⁻¹ ≠ 0 by rwa [← div_eq_mul_inv]))
  rw [lt_div_iff₀ S.hl,div_lt_iff₀ S.hl] at hp
  constructor <;> linarith [hp.1,hp.2]

lemma front_integral (i : Fin (n+1)) :
    (∫ x in Ioo S.A S.B, S.front i x) =
      S.B - S.A - (i.val + if b = .D then S.R.α else 0)*l := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le S.hab.le]
  by_cases h : running b i
  · obtain ⟨h₀,h₁,hc⟩ := S.middle i h
    have ha : (S.A - S.c i)/l ≤ 0 := (div_le_iff₀ S.hl).mpr (by linarith)
    have hb : 1 ≤ (S.B - S.c i)/l := (le_div_iff₀ S.hl).mpr (by linarith)
    have hft := S.R.smooth.continuous
    unfold front
    rw [intervalIntegral.integral_comp_sub_right (fun y => S.R.f (y/l)) (S.c i),
      intervalIntegral.integral_comp_div _ S.hl.ne',smul_eq_mul,
      ← intervalIntegral.integral_add_adjacent_intervals (hft.intervalIntegrable _ 0)
        (hft.intervalIntegrable 0 _),
      ← intervalIntegral.integral_add_adjacent_intervals (hft.intervalIntegrable 0 1)
        (hft.intervalIntegrable 1 _)]
    have hleft : (∫ x in (S.A - S.c i)/l..0, S.R.f x) = 0 := by
      rw [intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) (by
        intro x hx; rw [uIcc_of_le ha] at hx; exact S.R.left x (hx.2.trans S.R.pos.le))]
      simp
    have hright : (∫ x in 1..(S.B-S.c i)/l, S.R.f x) = (S.B-S.c i)/l - 1 := by
      rw [intervalIntegral.integral_congr (g:=fun _ => (1:ℝ)) (by
        intro x hx; rw [uIcc_of_le hb] at hx; exact S.R.right x (by linarith [S.R.pos,hx.1]))]
      simp
    rw [hleft,hright]
    by_cases hD : b = .D <;> simp only [hc,hD,ite_true,ite_false,Ramp.α] <;>
      field_simp [S.hl.ne'] <;> ring
  · simp only [running,not_or] at h
    have hi := h.1
    have hw := S.width
    simp only [extra,ite_eq_right hi,add_zero] at hw
    simp only [ite_eq_right hi,add_zero]
    by_cases h0 : i.val = 0
    · rw [show i = 0 from Fin.ext h0,intervalIntegral.integral_congr (g:=fun _ => (1:ℝ)) (by
        intro x hx; rw [uIcc_of_le S.hab.le] at hx
        exact S.front_one (by linarith [hx.1,S.first hi,mul_nonneg S.R.pos.le S.hl.le]))]
      simp
    · have hn : i = Fin.last n := Fin.ext (by simp; omega)
      rw [hn,intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) (by
        intro x hx; rw [uIcc_of_le S.hab.le] at hx
        exact S.front_zero (by linarith [hx.2,S.last hi,mul_nonneg S.R.pos.le S.hl.le]))]
      simp [hw]

lemma mass (i : Fin n) : (∫ x in Ioo S.A S.B, S.hat i x) = l := by
  have hc (k : Fin (n+1)) := (S.front_smooth k).continuous.integrableOn_Icc (μ := volume) (a:=S.A) (b:=S.B)
  unfold hat
  rw [MeasureTheory.integral_sub ((hc _).mono_set Ioo_subset_Icc_self)
    ((hc _).mono_set Ioo_subset_Icc_self),S.front_integral,S.front_integral]
  simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
  ring

lemma nonneg (i : Fin n) (x : ℝ) : 0 ≤ S.hat i x := by
  apply sub_nonneg.mpr
  apply S.R.mono
  exact div_le_div_of_nonneg_right (by linarith [S.space i.castSucc i.succ (by simp),S.hl]) S.hl.le

lemma net (x : ℝ) : (∑ i, S.hat i x) = S.front 0 x - S.front (Fin.last n) x := by
  have h := (Fin.sum_univ_castSucc fun i : Fin (n+1) => S.front i x).symm.trans
    (Fin.sum_univ_succ fun i : Fin (n+1) => S.front i x)
  simp only [hat,Finset.sum_sub_distrib]
  linarith

lemma net_le (x : ℝ) : (∑ i, S.hat i x) ≤ 1 := by
  rw [S.net]
  exact sub_le_self _ (S.R.nonneg _) |>.trans (S.R.le_one _)

lemma net_eq {x : ℝ} (hx : x ∈ Ioo S.A S.B) (hb : b ≠ .D) : (∑ i, S.hat i x) = 1 := by
  have h := mul_nonneg S.R.pos.le S.hl.le
  rw [S.net,S.front_zero (i:=Fin.last n) (by linarith [S.last hb,hx.2]),S.front_one (by
    linarith [S.first hb,hx.1]),sub_zero]

lemma small {i : Fin n} {x : ℝ} (hx : S.hat i x ≠ 0) :
    S.c i.castSucc + S.R.gap*l < x ∧ x < S.c i.succ + (1-S.R.gap)*l := by
  have h := S.space i.castSucc i.succ (by simp)
  have hl := S.hl
  constructor <;> by_contra! hu <;> apply hx
  · rw [hat,S.front_zero hu,S.front_zero (by linarith),sub_zero]
  · rw [hat,S.front_one (by linarith),S.front_one hu,sub_self]

lemma close {i : Fin n} {x : ℝ} (hx : S.hat i x ≠ 0) :
    |x - (S.A + i.val*l)| ≤ 2*l := by
  obtain ⟨h,h'⟩ := S.small hx
  have ha := (S.range i.castSucc).1
  have hb := (S.range i.succ).2
  simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one] at ha hb
  rw [abs_le]
  constructor <;> linarith [S.hl,mul_nonneg S.R.pos.le S.hl.le]

lemma support_inner (h : b = .D) {i : Fin n} {x : ℝ} (hx : S.hat i x ≠ 0) :
    S.A + S.R.gap*l ≤ x ∧ x ≤ S.B-S.R.gap*l := by
  obtain ⟨h₁,h₂⟩ := S.small hx
  exact ⟨by linarith [(S.middle i.castSucc (Or.inl h)).1],
    by linarith [(S.middle i.succ (Or.inl h)).2.1]⟩

lemma price (i : Fin (n+1)) :
    (∫ x in Ioo S.A S.B, (deriv (S.front i) x)^2) ≤
      if running b i then L/l else 0 := by
  have hc := (S.front_smooth i).continuous_deriv (by simp)
  split
  · have he := (S.R.slope 0).1.trans (S.R.slope 0).2
    have hp := div_nonneg he S.hl.le
    have hi : (∫ x in S.A..S.B, (deriv (S.front i) x)^2) ≤
        ∫ x in S.A..S.B, L/l * deriv (S.front i) x := by
      apply intervalIntegral.integral_mono_on S.hab.le ((hc.pow 2).intervalIntegrable _ _)
        ((continuous_const.mul hc).intervalIntegrable _ _)
      intro x _
      change (deriv (S.front i) x)^2 ≤ L/l * deriv (S.front i) x
      rw [sq,S.front_deriv]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (S.R.slope _).2 S.hl.le) (div_nonneg (S.R.slope _).1 S.hl.le)
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le S.hab.le]
    apply hi.trans
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_deriv_eq_sub
      (fun x _ => ((S.front_smooth i).differentiable (by simp)) x)
      (hc.intervalIntegrable _ _)]
    exact mul_le_of_le_one_right hp ((sub_le_self _ (S.R.nonneg _)).trans (S.R.le_one _))
  next h =>
    have hzero (x : ℝ) (hx : x ∈ Ioo S.A S.B) : deriv (S.front i) x = 0 := by
      by_contra hi
      obtain ⟨h₁,h₂⟩ := S.front_deriv_support hi
      simp only [running,not_or] at h
      have hd := h.1
      by_cases h0 : i.val = 0
      · rw [show i = 0 from Fin.ext h0] at h₂; linarith [hx.1,S.first hd]
      · rw [show i = Fin.last n from Fin.ext (by simp; omega)] at h₁; linarith [hx.2,S.last hd]
    rw [setIntegral_congr_fun measurableSet_Ioo (g:=fun _ => 0) (by
      intro x hx; simp [hzero x hx]),integral_zero]

end Line
end Debye.Hat
