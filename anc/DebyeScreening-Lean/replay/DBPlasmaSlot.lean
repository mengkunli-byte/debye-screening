import DBPlasmaRaw

/-! Labelled one- and two-slot integrals. No exchangeability or symmetry
of weights is assumed; the untilted neutral law supplies every labelling. -/

open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.Plasma

variable {d : ℝ} {q : Square} {μ : Law} {k : ℕ}

def slot (l : Marks k) (w : Weight) (x : Positions k) : ℂ := signed (w (x l)) l.2

lemma slot_meas (l : Marks k) (w : Weight) : Measurable (slot l w) := by
  have hw : Measurable (fun x : Positions k => w (x l)) :=
    w.meas.comp (measurable_pi_apply _)
  unfold slot signed
  by_cases h : l.2 = true
  · simp only [h, ↓reduceIte]
    exact hw
  · simp only [h]
    exact (show Continuous (fun y : ℂ => star y) from continuous_star).measurable.comp hw

lemma slot_norm (l : Marks k) (w : Weight) (x : Positions k) : ‖slot l w x‖ = ‖w (x l)‖ := by
  unfold slot signed
  split <;> simp

lemma Bare.slot_int (h : Bare d q μ) (l : Marks k) (w : Weight) :
    IntegrableOn (fun x => slot l w x * density d k x) (config q k) := by
  obtain ⟨C,hC⟩ := w.bdd
  exact ((h.int k).ofReal (𝕜:=ℂ)).bdd_mul (c:=C) (slot_meas l w).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [slot_norm]; exact hC _)

lemma Bare.slots_int (h : Bare d q μ) (l l' : Marks k) (w u : Weight) :
    IntegrableOn (fun x => slot l w x * slot l' u x * density d k x) (config q k) := by
  obtain ⟨C,hC⟩ := w.bdd
  simp_rw [mul_assoc]
  exact (h.slot_int l' u).bdd_mul (c:=C) (slot_meas l w).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [slot_norm]; exact hC _)

private lemma reduce_prod (S : Finset (Marks k)) (X : Marks k → ℂ)
    (l : Marks k) (hl : l ∈ S) (z : ℂ) (h : ∀ l' ∈ S.erase l, X l' = z) :
    (∏ i ∈ S, signed (X i) i.2) =
      signed (X l) l.2 * (z^(countSign true S - plus l.2) * (star z)^(countSign false S - minus l.2)) := by
  rw [← mul_prod_erase _ _ hl]
  congr 1
  calc
    _ = ∏ i ∈ S.erase l, signed z i.2 := prod_congr rfl (fun i hi => by rw [h i hi])
    _ = _ := by rw [prod_signed, count_erase true S l hl, count_erase false S l hl]; rfl

private lemma reduce_pair (X : Marks k → ℂ) (l l' : Marks k) (hl : l' ≠ l)
    (z : ℂ) (h : ∀ i, i ≠ l → i ≠ l' → X i = z) :
    (∏ i, signed (X i) i.2) =
      signed (X l) l.2 * (signed (X l') l'.2 *
        (z^(k-(plus l.2+plus l'.2)) * (star z)^(k-(minus l.2+minus l'.2)))) := by
  rw [← mul_prod_erase _ _ (mem_univ l)]
  have hl' : l' ∈ univ.erase l := mem_erase.mpr ⟨hl,mem_univ _⟩
  rw [reduce_prod _ X l' hl' z, count_erase true _ _ (mem_univ l),
    count_erase false _ _ (mem_univ l), count_univ, count_univ, Nat.sub_sub, Nat.sub_sub]
  · rfl
  · intro i hi
    exact h i (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1

lemma window_in (x : Positions k) (hx : x ∈ config q k) (i : Marks k) :
    q.window (x i) = 1 := Set.indicator_of_mem (hx i) (fun _ => (1:ℂ))

lemma Bare.slot (h : Bare d q μ) (l : Marks k) (w : Weight) :
    (∫ x in config q k, Plasma.slot l w x * density d k x) =
    ∫ a, mon q (k-plus l.2) (k-minus l.2) a * Vertex w l.2 a ∂μ := by
  let W := fun i => if i = l then w else q.window
  refine Eq.trans ?_ ((h.neutral k W).symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurable_config q k)] with x hx
    have he := reduce_prod univ (fun i => W i (x i)) l (mem_univ _) 1 (by
      intro i hi
      simp [W, (mem_erase.mp hi).1, window_in x hx])
    rw [he]
    simp [W, Plasma.slot]
  · apply integral_congr_ae
    refine Eventually.of_forall fun a => ?_
    dsimp only
    have he := reduce_prod univ (fun i => a.2 (W i)) l (mem_univ _) (a.2 q.window) (by
      intro i hi
      simp [W, (mem_erase.mp hi).1])
    rw [he, count_univ, count_univ]
    simp [W, mon, Vertex, mul_comm]

lemma Bare.slots (h : Bare d q μ) (l l' : Marks k) (hne : l' ≠ l) (w u : Weight) :
    (∫ x in config q k, Plasma.slot l w x * Plasma.slot l' u x * density d k x) =
    ∫ a, mon q (k-(plus l.2+plus l'.2)) (k-(minus l.2+minus l'.2)) a *
        (Vertex w l.2 a * Vertex u l'.2 a) ∂μ := by
  let W := fun i => if i = l then w else if i = l' then u else q.window
  refine Eq.trans ?_ ((h.neutral k W).symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurable_config q k)] with x hx
    have he := reduce_pair (fun i => W i (x i)) l l' hne 1 (by
      intro i hi hi'
      simp [W, hi, hi', window_in x hx])
    rw [he]
    simp [W, hne, Plasma.slot]
  · apply integral_congr_ae
    refine Eventually.of_forall fun a => ?_
    dsimp only
    have he := reduce_pair (fun i => a.2 (W i)) l l' hne (a.2 q.window) (by
      intro i hi hi'
      simp [W, hi, hi'])
    rw [he]
    simp only [W, hne, ↓reduceIte, mon, Vertex]
    ring

end Debye.Plasma
