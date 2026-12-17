import DBAngleGram

/-! Discrete sector resolution for the two-character Fourier expansion. -/
open Finset
noncomputable section
namespace Debye.Angular
variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def sgn (a : Bool) : ℤ := if a then 1 else -1
def minus (a b : Bool) : ℤ := if a = b then 0 else sgn a
def plus (a b : Bool) : ℤ := if a = b then sgn a else 0

lemma minus_add (a b : Bool) : 2 * minus a b = sgn a - sgn b := by
  cases a <;> cases b <;> norm_num [sgn,minus]
lemma plus_add (a b : Bool) : 2 * plus a b = sgn a + sgn b := by
  cases a <;> cases b <;> norm_num [sgn,plus]

abbrev Sign (ι : Type*) := ι → Bool
def comb (v : ι → E) (a : ι → ℝ) := ∑ i,a i • v i
def lift (v : ι → E) (a : ι → ℤ) := comb v fun i => (a i : ℝ)
def mark (v : ι → E) (x : Sign ι) := lift v fun i => sgn (x i)
def sector (q : ι → ℤ) (x : Sign ι) := ∑ i, sgn (x i)*q i
def diff (x y : Sign ι) := fun i => minus (x i) (y i)
def together (x y : Sign ι) := fun i => plus (x i) (y i)

lemma lift_diff (v : ι → E) (x y : Sign ι) :
    lift v (diff x y) = (2:ℝ)⁻¹ • (mark v x - mark v y) := by
  apply (eq_inv_smul_iff₀ (by norm_num : (2:ℝ) ≠ 0)).mpr
  unfold mark lift comb
  rw [Finset.smul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul,←sub_smul]
  congr 1
  dsimp [diff]
  exact_mod_cast minus_add (x i) (y i)

lemma lift_together (v : ι → E) (x y : Sign ι) :
    lift v (together x y) = (2:ℝ)⁻¹ • (mark v x + mark v y) := by
  apply (eq_inv_smul_iff₀ (by norm_num : (2:ℝ) ≠ 0)).mpr
  unfold mark lift comb
  rw [Finset.smul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul,←add_smul]
  congr 1
  dsimp [together]
  exact_mod_cast plus_add (x i) (y i)

lemma sector_diff (q : ι → ℤ) (x y : Sign ι) :
    2*(∑ i, diff x y i * q i) = sector q x - sector q y := by
  simp only [sector,diff, Finset.mul_sum, ← mul_assoc, minus_add,sub_mul,sum_sub_distrib]

lemma sector_sum (q : ι → ℤ) (x y : Sign ι) :
    2*(∑ i, together x y i * q i) = sector q x + sector q y := by
  simp only [sector,together, Finset.mul_sum, ← mul_assoc, plus_add,add_mul,sum_add_distrib]

/-- Compare real covariance only in the neutral subspace of the left-hand law. -/
def Majorizes (v : ι → E) (w : ι → F) (q : ι → ℤ) : Prop :=
  ∀ c : ι → ℝ, (∑ i, c i * (q i:ℝ)) = 0 → ‖comb w c‖^2 ≤ ‖comb v c‖^2

lemma expand_mark {n : ℕ} (x y : Fin n → Sign ι) (c : Fin n → ℝ) (v : ι → E) :
    (∑ j,c j • (mark v (x j) - mark v (y j))) =
      comb v (fun i => ∑ j,c j * ((sgn (x j i):ℝ)-sgn (y j i))) := by
  unfold mark lift comb
  simp only [←Finset.sum_sub_distrib,←sub_smul,Finset.smul_sum,smul_smul,Finset.sum_smul]
  rw [sum_comm]

lemma majorizes_mark {v : ι → E} {w : ι → F} {q : ι → ℤ} (h : Majorizes v w q)
    (r : Sign ι → Sign ι) (hr : ∀ x, sector q (r x) = sector q x) :
    Dominates (fun x => mark v x - mark v (r x)) (fun x => mark w x - mark w (r x)) := by
  intro n x c
  change ‖∑ j,c j • (mark w (x j) - mark w ((r ∘ x) j))‖^2 ≤ ‖∑ j,c j • (mark v (x j) - mark v ((r ∘ x) j))‖^2
  rw [expand_mark x (r ∘ x) c v,expand_mark x (r ∘ x) c w]
  apply h
  simp only [Finset.sum_mul,mul_assoc,sub_mul, Function.comp_apply]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [← Finset.mul_sum,sum_sub_distrib]
  have he := congrArg (fun t : ℤ => (t:ℝ)) (hr (x j))
  simp only [sector, Int.cast_sum,Int.cast_mul] at he
  rw [he,sub_self,mul_zero]

def fourier (v : ι → E) (q a : ι → ℤ) : ℝ :=
  if (∑ i,a i*q i) = 0 then Real.exp (-(‖lift v a‖^2)/2) else 0

lemma fourier_product {v : ι → E} {w : ι → F} {q p : ι → ℤ}
    (h : Majorizes v w q) (hp : p = q ∨ p = 0) :
    KernelPSD (fun x y => fourier v q (diff x y) * fourier w p (together x y)) := by
  classical
  have chooseR (z : ℤ) : ∃ y : Sign ι, ∀ x, sector q x = z → sector q y = z := by
    by_cases hn : ∃ x,sector q x = z
    · exact ⟨hn.choose,fun _ _ => hn.choose_spec⟩
    · exact ⟨fun _ => false,fun x hx => (hn ⟨x,hx⟩).elim⟩
  choose r hr using chooseR
  let m := fun x => if sector p x = 0 then (1:ℝ) else 0
  have hx := sectors (mark v) (mark w) (sector q) (r ∘ sector q)
    (fun x y he => congrArg r he) (majorizes_mark h _ (fun x => hr _ x rfl)) m
  convert hx using 1
  funext x y
  have hd := sector_diff q x y
  have hs := sector_sum p x y
  by_cases he : sector q x = sector q y
  · have he' : sector p x = sector p y := by
      rcases hp with rfl | rfl
      · exact he
      · simp [sector]
    have h0 : (∑ i,diff x y i * q i) = 0 := by omega
    simp only [fourier,h0,he,ite_true,m,he']
    by_cases hj : sector p y = 0
    · have hk : (∑ i,together x y i * p i) = 0 := by omega
      rw [ite_eq_left hk,ite_eq_left hj,one_mul,mul_one,lift_diff,lift_together,norm_smul,norm_smul]
      norm_num
      congr 2 <;> ring
    · have hk : (∑ i,together x y i * p i) ≠ 0 := by omega
      simp [hj,hk]
  · have h0 : (∑ i,diff x y i * q i) ≠ 0 := by omega
    simp [fourier,h0,he]

end Debye.Angular
