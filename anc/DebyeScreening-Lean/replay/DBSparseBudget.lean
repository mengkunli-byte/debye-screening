import DBAnimalMoment
import DBCurl

/-! Quantitative loss for exceptional plateaux; one bound treats both
a macroscopic component and a positive area fraction of small hulls. -/
noncomputable section
open Finset MeasureTheory
namespace Debye.Cross

def square (n : ℕ) := range (n+1) ×ˢ range (n+1)

lemma square_mem (n : ℕ) (x : Cell) : x ∈ square n ↔ InBox n x := by
  simp only [square,mem_product,mem_range,Nat.lt_succ_iff,InBox]

lemma square_card (n : ℕ) : (square n).card = (n+1)^2 := by
  rw [square,card_product,card_range,sq]

def clip (n l : ℕ) : ℝ := min (l:ℝ) n ^ 2 / n

lemma clip_nonneg (n l : ℕ) : 0 ≤ clip n l := by unfold clip; positivity

lemma exp_tangent (x : ℝ) : Real.exp x-1 ≤ Real.exp x*x := by
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hh
  linarith

lemma clip_bound {n : ℕ} (hn : 0 < n) (l : ℕ) :
    Real.exp (clip n l)-1 ≤ (4*Real.exp 1)^l / n := by
  have hl : (l:ℝ) ≤ (2:ℝ)^l := by exact_mod_cast (Nat.lt_two_pow_self (n:=l)).le
  have hd : min (l:ℝ) n ^ 2 ≤ (4:ℝ)^l := by
    rw [show (4:ℝ)=2^2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) ((min_le_left _ _).trans hl) 2
  have hx : clip n l ≤ (l:ℝ) := by
    rw [clip,div_le_iff₀ (by positivity),sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (by positivity) (by positivity)
  have hh : Real.exp (clip n l) ≤ (Real.exp 1)^l := by
    rw [← Real.exp_nat_mul,mul_one]
    exact Real.exp_le_exp.mpr hx
  calc
    _ ≤ _ := exp_tangent _
    _ ≤ (Real.exp 1)^l * ((4:ℝ)^l / n) :=
      mul_le_mul hh (div_le_div_of_nonneg_right hd (by positivity)) (clip_nonneg _ _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

lemma small_geom {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1/128) (n : ℕ) :
    ∑ i ∈ range n, x^(i+1) ≤ 1/64 := by
  have hs := sum_nonneg (s:=range n) (f:=fun i => x^i) (fun _ _ => by positivity)
  have hg : ∑ i ∈ range n, x^i ≤ 2 := by
    nlinarith [geom_sum_mul x n,show 0 ≤ x^n by positivity]
  calc
    _ = (∑ i ∈ range n, x^i)*x := by simp only [pow_succ,sum_mul]
    _ ≤ 2*(1/128) := mul_le_mul hg hh hx (by norm_num)
    _ = _ := by norm_num

lemma by_length {T : Animals} {E : Finset Cell} (hh : T ⊆ animals E) (f : Finset Cell → ℝ) :
    ∑ C ∈ T, f C =
      ∑ i ∈ range E.card, ∑ C ∈ T with C.card=i+1, f C := by
  have hm (C) (hC : C ∈ T) : C.card-1 ∈ range E.card := by
    obtain ⟨hs,hn,_⟩ := mem_animals.mp (hh hC)
    rw [mem_range]
    have := card_pos.mpr hn
    have := card_le_card hs
    omega
  rw [← sum_fiberwise_of_maps_to (g:=fun C : Finset Cell => C.card-1) hm f]
  apply sum_congr rfl
  intro i _
  apply sum_congr _ (fun _ _ => rfl)
  ext C
  simp only [mem_filter]
  exact and_congr_right fun hC => by have := card_pos.mpr (mem_animals.mp (hh hC)).2.1; omega

def Rate (p : ℝ) : Prop := 81*4*Real.exp 1*p ≤ 1/128

lemma area_markov_cost {p : ℝ} (hp : 0 ≤ p) (hr : Rate p)
    {n : ℕ} (hn : 0 < n) :
    (∑ C ∈ animals (square n), (Real.exp (clip n C.card)-1)*p^C.card) ≤ n/16 := by
  let E := square n
  let x := 81*4*Real.exp 1*p
  have hxn : 0 ≤ x := by unfold x; positivity
  have hl (l : ℕ) :
      (∑ C ∈ animals E with C.card=l, (Real.exp (clip n C.card)-1)*p^C.card) ≤
      E.card*(x^l/(n:ℝ)) := by
    have hc : (((animals E).filter (fun C => C.card=l)).card:ℝ) ≤ E.card*(81:ℝ)^l :=
      by exact_mod_cast animals_count E l
    calc
      _ ≤ ∑ _C ∈ animals E with _C.card=l,
          ((4*Real.exp 1)^l / n)*p^l := by
          apply sum_le_sum
          intro C hC
          rw [(mem_filter.mp hC).2]
          exact mul_le_mul_of_nonneg_right (clip_bound hn _) (by positivity)
      _ = ((animals E).filter (fun C => C.card=l)).card * (((4*Real.exp 1)^l / n)*p^l) := by
          rw [sum_const,nsmul_eq_mul]
      _ ≤ E.card*81^l * (((4*Real.exp 1)^l / (n:ℝ))*p^l) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by unfold x; simp only [mul_pow]; ring
  change (∑ C ∈ animals E, _) ≤ _
  rw [by_length (E:=E) (T:=animals E) (Subset.refl _) _]
  calc
    _ ≤ ∑ i ∈ range E.card, E.card*(x^(i+1)/(n:ℝ)) := sum_le_sum fun i _ => hl _
    _ = E.card * (∑ i ∈ range E.card, x^(i+1)) / (n:ℝ) := by
      simp only [← mul_sum,← sum_div, mul_div_assoc]
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      have he : (E.card:ℝ) ≤ 4*(n:ℝ)^2 := by
        unfold E
        rw [square_card]
        push_cast
        nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
      have hg := small_geom hxn hr E.card
      linarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) E.card)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Ω → Finset Cell} {p : ℝ}

def areaFail (n : ℕ) (B : Finset Cell) := (n:ℝ)/4 ≤ ∑ C ∈ components B, clip n C.card

theorem Sparse.area (h : Sparse μ B p) (hr : Rate p)
    {n : ℕ} (hn : 0 < n) (hE : ∀ ω, B ω ⊆ square n) :
    μ.real {ω | areaFail n (B ω)} ≤ Real.exp (-(n:ℝ)/8) := by
  apply (h.markov hE (fun C => clip n C.card) (fun _ => clip_nonneg _ _) (n/4)).trans
  exact Real.exp_le_exp.mpr (by linarith [area_markov_cost h.nonneg hr hn,Nat.cast_nonneg (α:=ℝ) n])

lemma area_good {n : ℕ} {B : Finset Cell} (hn : 0 < n) (hh : ¬areaFail n B) :
    (∀ C ∈ components B, C.card ≤ n) ∧
    4*((components B).biUnion hull).card < (n+1)^2 := by
  have h := lt_of_not_ge hh
  have hle (C : Finset Cell) (hc : C ∈ components B) : C.card ≤ n := by
    have h1 := single_le_sum (f:=fun D : Finset Cell => clip n D.card)
      (fun _ _ => clip_nonneg _ _) hc
    by_contra! he
    have h2 : clip n C.card = n := by
      rw [clip,min_eq_right (Nat.cast_le.mpr he.le),sq,mul_div_cancel_right₀ _ (by positivity)]
    linarith
  refine ⟨hle,?_⟩
  have hs : ∑ C ∈ components B, clip n C.card =
      ((∑ C ∈ components B, C.card^2:ℕ):ℝ) / n := by
    rw [Nat.cast_sum,sum_div]
    apply sum_congr rfl
    intro C hc
    rw [clip,min_eq_left (Nat.cast_le.mpr (hle C hc)),Nat.cast_pow]
  rw [hs,div_lt_iff₀ (by positivity)] at h
  have hc : ((components B).biUnion hull).card ≤ ∑ C ∈ components B, C.card^2 :=
    card_biUnion_le.trans (sum_le_sum fun C _ => hull_area C)
  have he : 4*(∑ C ∈ components B, C.card^2) < (n+1)^2 := by
    have ha : (4:ℝ)*((∑ C ∈ components B, C.card^2:ℕ):ℝ) < ((n:ℝ)+1)^2 := by
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact_mod_cast ha
  omega

end Debye.Cross
