import DBTemplates
import DBAnimal
import DBRatioEvent

/-!
# Pair counting at a single station

All pair events may be dependent. Restriction to a contiguous subwalk
is deterministic. The measurable proxy counts all certified pairs; no
measurable selection of a crossing is required.
-/
noncomputable section
open Finset MeasureTheory
namespace Debye.Cross

lemma size_interval {T : Finset ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hd : ∀ i ∈ T, ∀ j ∈ T, (j:ℝ)-i ≤ u) : (T.card:ℝ) ≤ u+1 := by
  rcases eq_empty_or_nonempty T with h|h
  · simp [h]; linarith
  let a := T.min' h
  let b := T.max' h
  have ha : a ∈ T := min'_mem _ h
  have hb : b ∈ T := max'_mem _ h
  have he : T ⊆ Icc a b := fun _ hi => mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
  have hh := card_le_card he
  rw [Nat.card_Icc] at hh
  have hn : T.card + a ≤ b+1 := by have := mem_Icc.mp (he ha); omega
  have hc : (T.card:ℝ)+a ≤ b+1 := by exact_mod_cast hn
  linarith [hd a ha b hb]

lemma strip_area {S : Finset Cell} {D : Strip} {η : ℝ}
    (hs : ∀ z ∈ S, D.Inside η z) (hr : 1 ≤ D.r) (he : 1 ≤ η*D.r) :
    (S.card:ℝ) ≤ 46*η*(D.r:ℝ)^2 := by
  let T := S.image Prod.fst
  have ht : (T.card:ℝ) ≤ 2*D.r := by
    apply le_trans (size_interval (u:=(D.r:ℝ)) (by positivity) ?_)
    · linarith [show (1:ℝ) ≤ D.r by exact_mod_cast hr]
    intro i hi j hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    linarith [abs_le.mp (hs v hv).1,abs_le.mp (hs w hw).1,Nat.cast_nonneg (α:=ℝ) D.r]
  have hline (i : ℕ) : ((S.filter (fun z => z.1=i)).card:ℝ) ≤ 23*η*D.r := by
    let F := S.filter (fun z => z.1=i)
    have hin : Set.InjOn Prod.snd (F : Set Cell) := by
      intro x hx y hy he
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
    change (F.card:ℝ) ≤ _
    rw [← card_image_of_injOn hin]
    apply le_trans (size_interval (u:=22*η*D.r) (by linarith) ?_)
    · linarith
    intro j hj k hk
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hk
    obtain ⟨hv,hev⟩ := mem_filter.mp hv
    obtain ⟨hw,hew⟩ := mem_filter.mp hw
    have hv' := abs_le.mp (hs v hv).2.2
    have hw' := abs_le.mp (hs w hw).2.2
    unfold off at hv' hw'
    rw [hev] at hv'
    rw [hew] at hw'
    linarith
  have hc : (S.card:ℝ) = ∑ i ∈ T, ((S.filter (fun z => z.1=i)).card:ℝ) := by
    have hmap (z) (hz : z ∈ S) : z.1 ∈ T := mem_image_of_mem _ hz
    simpa using (sum_fiberwise_of_maps_to (g:=Prod.fst) hmap (fun _ => (1:ℝ))).symm
  rw [hc]
  calc
    _ ≤ ∑ _i ∈ T, 23*η*D.r := sum_le_sum fun i _ => hline i
    _ = (T.card:ℝ) * (23*η*D.r) := by simp
    _ ≤ 2*D.r*(23*η*D.r) := mul_le_mul_of_nonneg_right ht (by linarith)
    _ = _ := by ring

def segment (w : ℕ → Cell) (i j : ℕ) :=
  (Icc (min i j) (max i j)).image w

lemma mem_segment {w : ℕ → Cell} {i j l : ℕ} (h : Between i j l) :
    w l ∈ segment w i j := mem_image_of_mem w (mem_Icc.mpr h)

lemma Walk.segment_connected {w : ℕ → Cell} {n i j : ℕ}
    (hw : Walk w n) (hi : i ≤ n) (hj : j ≤ n) : Connected (segment w i j) := by
  intro P u hu v hv hp hn
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp ha
  obtain ⟨h₃,h₄⟩ := mem_Icc.mp hb
  obtain ⟨c,d,hc,hc',hd,hd',he,he',hu,hv⟩ :=
    step_between (fun l => P (w l)) (i:=a) (j:=b) hp hn rfl rfl
  exact ⟨w c,mem_segment (by unfold Between; omega),w d,mem_segment (by unfold Between; omega),
    hu,hv,hw.near (by omega) (by omega) he he'⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Cell → Cell → Set Ω} {E : Finset Cell} {K : ℝ}

structure PairControl (μ : Measure Ω) (X : Cell → Cell → Set Ω) (E : Finset Cell)
    (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  measurable : ∀ x ∈ E, ∀ y ∈ E, MeasurableSet (X x y)
  budget : ∀ S ⊆ E, ∑ x ∈ S, ∑ y ∈ S, μ.real (X x y) ≤ K*S.card

/-- All cells on a physical open path belong to a single cluster. -/
def Certifies (X : Cell → Cell → Set Ω) (E : Finset Cell) (ω : Ω) (w : ℕ → Cell)
    (n : ℕ) : Prop :=
  Walk w n ∧ (∀ i ≤ n, w i ∈ E) ∧ (∀ i ≤ n, ∀ j ≤ n, ω ∈ X (w i) (w j))

omit [MeasurableSpace Ω] in
lemma Certifies.part {ω : Ω} {w : ℕ → Cell} {n i j : ℕ}
    (hc : Certifies X E ω w n) (hi : i ≤ n) (hj : j ≤ n) :
    segment w i j ⊆ E ∧
      ∀ x ∈ segment w i j, ∀ y ∈ segment w i j, ω ∈ X x y := by
  have hm (x) (hx : x ∈ segment w i j) : ∃ k ≤ n, w k = x := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    exact ⟨k,by have := mem_Icc.mp hk; omega,rfl⟩
  constructor
  · intro x hx
    obtain ⟨k,hk,rfl⟩ := hm x hx
    exact hc.2.1 k hk
  · intro x hx y hy
    obtain ⟨k,hk,rfl⟩ := hm x hx
    obtain ⟨l,hl,rfl⟩ := hm y hy
    exact hc.2.2 k hk l hl

lemma PairControl.many (h : PairControl μ X E K)
    {S : Finset Cell} (hs : S ⊆ E) {u : ℝ} (hu : 0 ≤ u) {A : Set Ω}
    (hw : ∀ ω ∈ A, ∃ C ⊆ S, u ≤ (C.card:ℝ) ∧ ∀ x ∈ C, ∀ y ∈ C, ω ∈ X x y) :
    u^2*μ.real A ≤ K*S.card := by
  classical
  let P : Set Ω := ⋃ C ∈ S.powerset.filter (fun C => u ≤ (C.card:ℝ)),
    ⋂ x ∈ C, ⋂ y ∈ C, X x y
  have hp : MeasurableSet P := by
    apply MeasurableSet.biUnion (Finset.countable_toSet _)
    intro C hc
    have hh := mem_powerset.mp (mem_filter.mp hc).1
    apply MeasurableSet.biInter (Finset.countable_toSet _)
    intro x hx
    apply MeasurableSet.biInter (Finset.countable_toSet _)
    intro y hy
    exact h.measurable x (hs (hh hx)) y (hs (hh hy))
  have hsub : A ⊆ P := by
    intro ω hω
    obtain ⟨C,hc,hh,hx⟩ := hw ω hω
    exact Set.mem_iUnion₂.mpr ⟨C,mem_filter.mpr ⟨mem_powerset.mpr hc,hh⟩,
      Set.mem_iInter₂.mpr fun x hx' => Set.mem_iInter₂.mpr (hx x hx')⟩
  have hpp (ω) (hω : ω ∈ P) : ∃ C ⊆ S, u ≤ (C.card:ℝ) ∧
      ∀ x ∈ C, ∀ y ∈ C, ω ∈ X x y := by
    obtain ⟨C,hc,h⟩ := Set.mem_iUnion₂.mp hω
    exact ⟨C,mem_powerset.mp (mem_filter.mp hc).1,(mem_filter.mp hc).2,
      fun x hx => Set.mem_iInter₂.mp (Set.mem_iInter₂.mp h x hx)⟩
  choose! C hc hl hx using hpp
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top μ _))
    (sq_nonneg _)).trans ((pair_budget μ S (fun x => {ω | x ∈ C ω}) X P hp
      (fun x hx y hy => h.measurable _ (hs hx) _ (hs hy)) hu ?_ ?_).trans (h.budget S hs))
  · intro ω hω
    rw [hits_count]
    have hh : S.filter (fun x => ω ∈ {ω | x ∈ C ω}) = C ω := by
      ext x
      simp only [mem_filter,Set.mem_ofPred_eq]
      exact and_iff_right_of_imp (fun h' => hc ω hω h')
    rw [hh]
    exact hl ω hω
  · exact fun ω hω x _ y _ hx' hy' => hx ω hω x hx' y hy'

/-- The cost of a single narrow strip is linear in its relative width. -/
theorem PairControl.strip (h : PairControl μ X E K)
    {D : Strip} {η : ℝ} (hr : 1 ≤ D.r) (he : 1 ≤ η*D.r) {A : Set Ω}
    (hw : ∀ ω ∈ A, ∃ w n, Certifies X E ω w n ∧ D.Crossed η w n) :
    μ.real A ≤ 184000000*K*η := by
  classical
  let S := E.filter (D.Inside η)
  have hs : S ⊆ E := filter_subset _ _
  have hh : (S.card:ℝ) ≤ 46*η*(D.r:ℝ)^2 := strip_area (fun _ hz => (mem_filter.mp hz).2) hr he
  have hp : ((D.r:ℝ)/2000)^2*μ.real A ≤ K*S.card := by
    apply h.many hs (by positivity)
    intro ω hω
    obtain ⟨w,n,hc,i,hi,j,hj,hd,hw'⟩ := hw ω hω
    obtain ⟨htu,htu'⟩ := hc.part hi hj
    have h₁ : w i ∈ segment w i j := mem_segment (by unfold Between; omega)
    have h₂ : w j ∈ segment w i j := mem_segment (by unfold Between; omega)
    refine ⟨segment w i j,?_,hd.trans ((hc.1.segment_connected hi hj).real_diam h₁ h₂),htu'⟩
    intro z hz
    refine mem_filter.mpr ⟨htu hz,?_⟩
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
    exact hw' l (mem_Icc.mp hl)
  have hn : 0 < (D.r:ℝ) := Nat.cast_pos.mpr hr
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hn)).mp
  linarith [mul_le_mul_of_nonneg_left hh h.nonneg]

end Debye.Cross
