import DBStripCost

/-!
# The quantitative macroscopic crossing inequality

Only a one-box connected-pair estimate and the product comparison for
differently sized separated boxes are inputs. The estimate below is
finite-scale, before taking either the mesh or the exhaustion limit.
-/
noncomputable section
open Finset MeasureTheory
namespace Debye.Cross

structure Trial (Ψ : Type*) [MeasurableSpace Ψ] where
  μ : Measure Ψ
  finite : IsFiniteMeasure μ
  cells : Finset Cell
  pair : Cell → Cell → Set Ψ
  event : Set Ψ

def Trial.prob {Ψ : Type*} [MeasurableSpace Ψ] (T : Trial Ψ) := T.μ.real T.event

def Eligible (E : Finset Cell) (η : ℝ) (r L : ℕ) (D : Strip) :=
  r/2^L ≤ D.r ∧ D.r ≤ r ∧ ∃ z ∈ E, D.Inside η z

variable {Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]

structure Compare (μ : Measure Ω) (A : Strip → Set Ω) (Q : Strip → Trial Ψ)
    (E : Finset Cell) (η : ℝ) (r L : ℕ) (K C : ℝ) : Prop where
  cost : 0 ≤ C
  pair : ∀ D, Eligible E η r L D → PairControl (Q D).μ (Q D).pair (Q D).cells K
  single : ∀ D, Eligible E η r L D → ∀ ω ∈ (Q D).event,
    ∃ w n, Certifies (Q D).pair (Q D).cells ω w n ∧ D.Crossed η w n
  joint : ∀ (S : Finset Position) (U : Position → Strip),
    (∀ z ∈ S, Eligible E η r L (U z)) →
    (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → (U z).Apart (U z')) →
    μ.real (⋂ z ∈ S, A (U z)) ≤ ∏ z ∈ S, C*(Q (U z)).prob

variable {μ : Measure Ω} {A : Strip → Set Ω} {Q : Strip → Trial Ψ}
    {E : Finset Cell} {K C : ℝ} {G : Gauge} {a r L H P : ℕ}

def useCost (C K η : ℝ) := C*(184000000*K*η)

omit [MeasurableSpace Ω] in
lemma eligible_of_cross {w : ℕ → Cell} {n : ℕ} (hw : ∀ i ≤ n, w i ∈ E)
    {d : Code H P L} (hd : d ∈ codes H P L)
    {z : Position} (hz : z ∈ tests d) (hh : (G.decode a r d z).Crossed G.η w n) :
    Eligible E G.η r L (G.decode a r d z) := by
  have hS : d.2.1 ⊆ range L :=
    mem_powerset.mp (mem_product.mp (mem_product.mp hd).2).1
  have ht := (mem_range.mp (hS (mem_product.mp hz).1)).le
  obtain ⟨i,hi,_,_,_,hb⟩ := hh
  exact ⟨Nat.div_le_div_left (Nat.pow_le_pow_right (by decide : 0<2) ht) (by positivity),
    Nat.div_le_self _ _,w i,hw i hi,hb i (by unfold Between; omega)⟩

lemma Compare.bill (h : Compare μ A Q E G.η r L K C) (hr : G.Ready r H P L)
    (hk : 0 ≤ K) (hs : useCost C K G.η ≤ 1)
    (a : ℕ) {d : Code H P L} (hd : d ∈ codes H P L) (ht : 2*L ≤ (tests d).card)
    (he : ∀ z ∈ tests d, Eligible E G.η r L (G.decode a r d z)) :
    μ.real (⋂ z ∈ tests d, A (G.decode a r d z)) ≤ useCost C K G.η ^ (2*L) := by
  have hn : 0 ≤ useCost C K G.η := by
    have := G.ηpos
    have := h.cost
    unfold useCost
    positivity
  have hb (z) (hz : z ∈ tests d) :
      C*(Q (G.decode a r d z)).prob ≤ useCost C K G.η := by
    let D := G.decode a r d z
    have hel : Eligible E G.η r L D := he z hz
    let _ := (Q D).finite
    have hl : 1 ≤ D.r := by have := (hr.lower le_rfl).1; have := hel.1; omega
    have hu : 1 ≤ G.η*D.r := by
      have hm : G.yr r L ≤ G.η*D.r :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hel.1) G.ηpos.le
      linarith [hr.fine,G.Mpos]
    exact mul_le_mul_of_nonneg_left ((h.pair D hel).strip hl hu (h.single D hel)) h.cost
  apply (h.joint (tests d) (G.decode a r d) he (fun _ hi _ hj hn =>
    hr.separated a d hd hi hj hn)).trans
  calc
    _ ≤ ∏ _z ∈ tests d, useCost C K G.η :=
      prod_le_prod₀ (fun _ _ => mul_nonneg h.cost measureReal_nonneg) hb
    _ = useCost C K G.η ^ (tests d).card := prod_const _
    _ ≤ _ := pow_le_pow_of_le_one hn hs ht

variable [IsFiniteMeasure μ] {X : Cell → Cell → Set Ω}

def PathOver (X : Cell → Cell → Set Ω) (E : Finset Cell) (A : Strip → Set Ω)
    (η : ℝ) (ω : Ω) (w : ℕ → Cell) (n : ℕ) :=
  Certifies X E ω w n ∧ ∀ D : Strip, D.Crossed η w n → ω ∈ A D

omit [MeasurableSpace Ω] in
lemma active_in {w : ℕ → Cell} {n : ℕ} {ω : Ω} (hc : Certifies X E ω w n) :
    Active w n ⊆ E ∧ ∀ x ∈ Active w n, ∀ y ∈ Active w n, ω ∈ X x y := by
  constructor
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hc.2.1 i (Nat.le_of_lt_succ (mem_range.mp hi))
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact hc.2.2 i (Nat.le_of_lt_succ (mem_range.mp hi)) j (Nat.le_of_lt_succ (mem_range.mp hj))

theorem Compare.short (h : Compare μ A Q E G.η r L K C) (hr : G.Ready r H P L)
    (hk : 0 ≤ K) (hs : useCost C K G.η ≤ 1) (a : ℕ)
    (hmax : ∀ z ∈ E, (z.2:ℝ) < H*(G.η*r)) {W : Set Ω}
    (hw : ∀ ω ∈ W, ∃ w n, PathOver X E A G.η ω w n ∧
      8*((Active w n).card:ℝ) ≤ G.M*r ∧
      ∃ u ∈ Active w n, ∃ v ∈ Active w n, u.1 ≤ a ∧ a+r ≤ v.1) :
    μ.real W ≤ H*(8*P*useCost C K G.η ^ 2)^L := by
  classical
  let good (d : Code H P L) := 2*L ≤ (tests d).card ∧
      ∀ z ∈ tests d, Eligible E G.η r L (G.decode a r d z)
  let T := (codes H P L).filter good
  let F (d : Code H P L) := ⋂ z ∈ tests d, A (G.decode a r d z)
  have hb (d) (hd : d ∈ T) : μ.real (F d) ≤ useCost C K G.η ^ (2*L) := by
    obtain ⟨hd',ht,he⟩ := mem_filter.mp hd
    exact h.bill hr hk hs a hd' ht he
  have hsub : W ⊆ ⋃ d ∈ T, F d := by
    intro ω hω
    obtain ⟨w,n,⟨hw₁,hw₂⟩,hcard,u,hu,v,hv,ha,hv'⟩ := hw ω hω
    obtain ⟨d,hd,ht,hc⟩ := hr.template hw₁.1 hu hv ha hv' hcard
      (fun x hx => hmax _ ((active_in hw₁).1 hx))
    exact Set.mem_iUnion₂.mpr ⟨d,mem_filter.mpr ⟨hd,ht,fun _ hz =>
      eligible_of_cross hw₁.2.1 hd hz (hc _ hz)⟩,
      Set.mem_iInter₂.mpr fun _ hz => hw₂ _ (hc _ hz)⟩
  apply (measureReal_mono hsub (measure_ne_top μ _)).trans
  apply (measureReal_biUnion_finset_le T F).trans
  have hn : (T.card:ℝ) ≤ (codes H P L).card := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  calc
    _ ≤ ∑ _d ∈ T, useCost C K G.η ^ (2*L) := sum_le_sum hb
    _ = T.card * useCost C K G.η ^ (2*L) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (codes H P L).card * useCost C K G.η ^ (2*L) := by
      apply mul_le_mul_of_nonneg_right hn
      rw [pow_mul]; positivity
    _ = _ := by rw [code_count]; push_cast; rw [pow_mul,mul_pow (8*(P:ℝ))]; ring

/-- From a finite family of possible root intervals to the desired bound. -/
theorem no_crossing (h : Compare μ A Q E G.η r L K C) (hr : G.Ready r H P L)
    (hc : PairControl μ X E K) (hs : useCost C K G.η ≤ 1)
    (hmax : ∀ z ∈ E, (z.2:ℝ) < H*(G.η*r))
    (J : Finset ℕ) {W : Set Ω}
    (hw : ∀ ω ∈ W, ∃ w n, PathOver X E A G.η ω w n ∧
      ∃ a ∈ J, ∃ u ∈ Active w n, ∃ v ∈ Active w n, u.1 ≤ a ∧ a+r ≤ v.1) :
    μ.real W ≤ K*E.card / (G.M*r/8)^2 + J.card*(H*(8*P*useCost C K G.η ^ 2)^L) := by
  classical
  let U : Set Ω := {ω | ∃ w n, Certifies X E ω w n ∧ G.M*r/8 ≤ ((Active w n).card:ℝ)}
  let V := fun a => {ω | ∃ w n, PathOver X E A G.η ω w n ∧
    8*((Active w n).card:ℝ) ≤ G.M*r ∧
    ∃ u ∈ Active w n, ∃ v ∈ Active w n, u.1 ≤ a ∧ a+r ≤ v.1}
  have hsub : W ⊆ U ∪ ⋃ a ∈ J, V a := by
    intro ω hω
    obtain ⟨w,n,hh,a,ha,hv⟩ := hw ω hω
    rcases le_total (G.M*r/8) ((Active w n).card:ℝ) with he|he
    · exact Or.inl ⟨w,n,hh.1,he⟩
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨a,ha,w,n,hh,by linarith,hv⟩)
  have hp : 0 < G.M*r/8 := by
    have h0 := (hr.lower (Nat.zero_le L)).1
    simp only [pow_zero,Nat.div_one] at h0
    have : 0 < r := by omega
    have := G.Mpos
    positivity
  apply (measureReal_mono hsub (measure_ne_top μ _)).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add
  · rw [le_div_iff₀ (by positivity),mul_comm]
    apply hc.many (Subset.refl _) hp.le
    rintro ω ⟨w,n,he,hl⟩
    exact ⟨_,(active_in he).1,hl,(active_in he).2⟩
  · apply (measureReal_biUnion_finset_le J V).trans
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun a _ => h.short hr hc.nonneg hs a hmax (fun _ hw => hw)

end Debye.Cross
