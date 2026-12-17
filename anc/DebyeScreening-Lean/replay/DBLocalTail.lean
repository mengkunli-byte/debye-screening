import DBSparseBudget

/-! A local estimate independent of the volume: a hull reaching a given
cell and having diameter at least D must spend at least D bad cells. -/
noncomputable section
open Finset MeasureTheory
namespace Debye.Cross

def zone (x : Cell) (l : ℕ) := Icc (x.1-l) (x.1+l) ×ˢ Icc (x.2-l) (x.2+l)

lemma zone_size (x : Cell) (l : ℕ) : (zone x l).card ≤ 9*4^l := by
  rw [zone,card_product,Nat.card_Icc,Nat.card_Icc]
  have hl := Nat.lt_two_pow_self (n:=l)
  rw [show 9*4^l = (3*2^l)*(3*2^l) by
    rw [← sq,mul_pow,← pow_mul,Nat.mul_comm l,pow_mul]; rfl]
  apply Nat.mul_le_mul <;> omega

lemma Connected.zone_mem {C : Finset Cell} (hc : Connected C)
    {x : Cell} (hx : x ∈ hull C) {u : Cell} (hu : u ∈ C) : u ∈ zone x C.card := by
  have ha := hc.diam hx (mem_hull hu)
  have hb := hc.diam (mem_hull hu) hx
  simp only [zone,mem_product,mem_Icc]
  omega

lemma Connected.hull_dist {C : Finset Cell} (hc : Connected C) {x y : Cell}
    (hx : x ∈ hull C) (hy : y ∈ hull C) :
    dist x y ≤ C.card := by
  have ha := hc.diam hx hy
  have hb := hc.diam hy hx
  apply max_le <;> rw [abs_sub_le_iff] <;> constructor <;> rw [sub_le_iff_le_add]
  · exact_mod_cast (show x.1 ≤ C.card+y.1 by omega)
  · exact_mod_cast (show y.1 ≤ C.card+x.1 by omega)
  · exact_mod_cast (show x.2 ≤ C.card+y.2 by omega)
  · exact_mod_cast (show y.2 ≤ C.card+x.2 by omega)

def localEvent (x : Cell) (D : ℝ) (B : Finset Cell) :=
  ∃ C ∈ components B, x ∈ hull C ∧ D ≤ (C.card:ℝ)

def places (E : Finset Cell) (x : Cell) (D : ℝ) :=
  (animals E).filter fun C => x ∈ hull C ∧ D ≤ (C.card:ℝ)

lemma local_count (E : Finset Cell) (x : Cell) (D : ℝ) (l : ℕ) :
    ((places E x D).filter (fun C => C.card=l)).card ≤ 9*4^l * 81^l := by
  apply le_trans _ (Nat.mul_le_mul_right _ (zone_size x l))
  apply rooted_count
  intro C hc
  obtain ⟨hh,hl⟩ := mem_filter.mp hc
  obtain ⟨h,hx,_⟩ := mem_filter.mp hh
  obtain ⟨_,⟨u,hu⟩,hc'⟩ := mem_animals.mp h
  exact ⟨hc',hl,u,by rw [← hl]; exact hc'.zone_mem hx hu,hu⟩

lemma local_cost {p : ℝ} (hp : 0 ≤ p) (hr : Rate p)
    (E : Finset Cell) (x : Cell) (D : ℝ) :
    (∑ C ∈ places E x D, Real.exp D * p^C.card) ≤ 1 := by
  let T := places E x D
  let u := 81*4*Real.exp 1*p
  have hn : 0 ≤ u := by unfold u; positivity
  have hs (l : ℕ) : (∑ C ∈ T with C.card=l, Real.exp D*p^C.card) ≤ 9*u^l := by
    have hn' : ((T.filter (fun C => C.card=l)).card:ℝ) ≤ 9*4^l*81^l :=
      by exact_mod_cast local_count E x D l
    calc
      _ ≤ ∑ C ∈ T with C.card=l, Real.exp l*p^l := by
        apply sum_le_sum
        intro C hc
        obtain ⟨h,hl⟩ := mem_filter.mp hc
        have hh := (mem_filter.mp h).2.2
        rw [hl] at hh ⊢
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hh) (by positivity)
      _ = (T.filter (fun C => C.card=l)).card * (Real.exp l*p^l) := by
        rw [sum_const,nsmul_eq_mul]
      _ ≤ 9*4^l*81^l*(Real.exp l*p^l) := mul_le_mul_of_nonneg_right hn' (by positivity)
      _ = _ := by
        have he : Real.exp l = Real.exp 1 ^ l := by rw [← Real.exp_nat_mul,mul_one]
        unfold u
        simp only [he,mul_pow]
        ring
  have hT : T ⊆ animals E := filter_subset _ _
  rw [by_length hT]
  calc
    _ ≤ ∑ i ∈ range E.card, 9*u^(i+1) := sum_le_sum fun _ _ => hs _
    _ ≤ 1 := by
      rw [← mul_sum]
      linarith [small_geom hn hr E.card]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Ω → Finset Cell} {p : ℝ}

theorem Sparse.local_bound (h : Sparse μ B p) (hr : Rate p)
    {E : Finset Cell} (hE : ∀ ω, B ω ⊆ E) (x : Cell) (D : ℝ) :
    μ.real {ω | localEvent x D (B ω)} ≤ Real.exp (-D) := by
  let T := places E x D
  let U := fun C : Finset Cell => {ω | C ⊆ B ω}
  have hs : {ω | localEvent x D (B ω)} ⊆ ⋃ C ∈ T, U C := by
    rintro ω ⟨C,hC,hx,hD⟩
    exact Set.mem_iUnion₂.mpr ⟨C,mem_filter.mpr ⟨comp_animals (hE ω) hC,hx,hD⟩,comp_sub hC⟩
  apply (measureReal_mono hs (measure_ne_top μ _)).trans
  apply (measureReal_biUnion_finset_le T U).trans
  apply (sum_le_sum (s:=T) (f:=fun C => μ.real (U C)) (g:=fun C => p^C.card)
    (fun C _ => h.bound C)).trans
  apply (mul_le_mul_iff_right₀ (Real.exp_pos D)).mp
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_sum]
  exact local_cost h.nonneg hr E x D

end Debye.Cross
