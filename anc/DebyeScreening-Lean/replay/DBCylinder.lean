import DBBase
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Extending bounded continuous cylinder estimates
The index set may be uncountable. There is no regularity assumption on the
marginal law, or assumption that the Borel and product σ-fields agree on
an uncountable product. Work on the original sample space instead.
-/
open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Debye

variable {Ω ι : Type} (X : ι → Ω → ℝ)

/-- Locality for the full σ-field of a collection of probes. -/
@[instance_reducible] def obsSpace : MeasurableSpace Ω :=
  ⨆ i, MeasurableSpace.comap (X i) inferInstance

/-- Continuous finite-dimensional cylinders, without the boundedness restriction. -/
def Cylinder (f : Ω → ℝ) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (k : S → ι) (p : (S → ℝ) → ℝ),
    Continuous p ∧ f = fun a => p (fun s => X (k s) a)

inductive SeqClosure : (Ω → ℝ) → Prop where
  | base {f} (hf : Cylinder X f) : SeqClosure f
  | limit {u : ℕ → Ω → ℝ} {f}
      (hu : ∀ n, SeqClosure (u n)) (h : ∀ a, Tendsto (fun n => u n a) atTop (𝓝 (f a))) :
        SeqClosure f

variable {X} {f g : Ω → ℝ}

lemma Cylinder.measurable [MeasurableSpace Ω] (hf : Cylinder X f)
    (hX : ∀ i, Measurable (X i)) : Measurable f := by
  obtain ⟨S,_,k,p,hp,rfl⟩ := hf
  exact hp.measurable.comp (Measurable.of_eval fun s => hX (k s))

lemma Cylinder.const (X : ι → Ω → ℝ) (c : ℝ) : Cylinder X (fun _ => c) :=
  ⟨Empty, inferInstance, Empty.elim, fun _ => c, continuous_const, rfl⟩

lemma Cylinder.comp (hf : Cylinder X f) {p : ℝ → ℝ} (hp : Continuous p) :
    Cylinder X (fun a => p (f a)) := by
  obtain ⟨S,h,k,q,hq,rfl⟩ := hf
  exact ⟨S,h,k,p ∘ q,hp.comp hq,rfl⟩

lemma Cylinder.binary (hf : Cylinder X f) (hg : Cylinder X g)
    {p : ℝ × ℝ → ℝ} (hp : Continuous p) : Cylinder X (fun a => p (f a, g a)) := by
  obtain ⟨S,_,j,q,hq,rfl⟩ := hf
  obtain ⟨T,_,k,r,hr,rfl⟩ := hg
  refine ⟨S ⊕ T,inferInstance,Sum.elim j k,
    fun x => p (q (fun s => x (.inl s)),r (fun t => x (.inr t))),?_,rfl⟩
  exact hp.comp ((hq.comp (continuous_pi fun s => continuous_apply (Sum.inl s))).prodMk
    (hr.comp (continuous_pi fun t => continuous_apply (Sum.inr t))))

lemma SeqClosure.measurable [MeasurableSpace Ω] (hf : SeqClosure X f)
    (hX : ∀ i, Measurable (X i)) : Measurable f := by
  induction hf with
  | base h => exact h.measurable hX
  | limit _ h ih => exact measurable_of_tendsto_metrizable ih (tendsto_pi_nhds.mpr h)

lemma SeqClosure.comp (hf : SeqClosure X f) {p : ℝ → ℝ} (hp : Continuous p) :
    SeqClosure X (fun a => p (f a)) := by
  induction hf with
  | base h => exact .base (h.comp hp)
  | limit _ h ih => exact .limit ih fun a => (hp.tendsto _).comp (h a)

lemma SeqClosure.binary (hf : SeqClosure X f) (hg : SeqClosure X g)
    {p : ℝ × ℝ → ℝ} (hp : Continuous p) : SeqClosure X (fun a => p (f a, g a)) := by
  induction hf with
  | base h =>
    induction hg with
    | base h' => exact .base (h.binary h' hp)
    | limit _ hl ih =>
      exact .limit ih fun a => (hp.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (hl a))
  | limit _ hl ih =>
    exact .limit ih fun a => (hp.tendsto _).comp ((hl a).prodMk_nhds tendsto_const_nhds)

private def yes (s : Set Ω) : Ω → ℝ := s.indicator (fun _ => 1)

private lemma yes_union {s t : Set Ω} (hs : SeqClosure X (yes s))
    (ht : SeqClosure X (yes t)) : SeqClosure X (yes (s ∪ t)) := by
  have e : yes (s ∪ t) = fun a => max (yes s a) (yes t a) := by
    ext a
    by_cases h : a ∈ s <;> by_cases k : a ∈ t <;> simp [h,k,yes]
  rw [e]
  exact hs.binary ht (p := fun z => max z.1 z.2) (continuous_fst.max continuous_snd)

@[instance_reducible] private def seqSpace (X : ι → Ω → ℝ) : MeasurableSpace Ω where
  MeasurableSet' s := SeqClosure X (yes s)
  measurableSet_empty := by
    simpa [yes] using (SeqClosure.base (Cylinder.const X 0))
  measurableSet_compl := by
    intro s hs
    have e : yes sᶜ = fun a => 1 - yes s a := by
      ext a
      by_cases h : a ∈ s <;> simp [h,yes]
    rw [e]
    exact hs.comp (p := fun x => 1 - x) (by fun_prop)
  measurableSet_iUnion := by
    intro s hs
    let t (n : ℕ) := ⋃ i ≤ n, s i
    have ht : ∀ n, SeqClosure X (yes (t n)) := by
      intro n
      induction n with
      | zero => simpa [t] using hs 0
      | succ n ih =>
        have : t (n+1) = t n ∪ s (n+1) := by
          ext a
          simp only [t,Set.mem_iUnion,exists_prop,Set.mem_union]
          constructor
          · rintro ⟨i,hi,h⟩
            rcases hi.eq_or_lt with rfl|hl
            · exact Or.inr h
            · exact Or.inl ⟨i,Nat.le_of_lt_succ hl,h⟩
          · rintro (⟨i,hi,h⟩ | h)
            · exact ⟨i, Nat.le_succ_of_le hi,h⟩
            · exact ⟨_,le_rfl,h⟩
        rw [this]; exact yes_union ih (hs _)
    refine .limit ht ?_
    intro a
    apply tendsto_nhds_of_eventually_eq
    by_cases h : a ∈ ⋃ i, s i
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      filter_upwards [eventually_ge_atTop i] with n hn
      have h' : a ∈ t n := Set.mem_iUnion₂.mpr ⟨i,hn,hi⟩
      simp [yes,h,h']
    · filter_upwards with n
      have h' : a ∉ t n := fun h' => by
        obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp h'
        exact h (Set.mem_iUnion.mpr ⟨i,hi⟩)
      simp [yes,h,h']

private lemma obsSpace_le (X : ι → Ω → ℝ) : obsSpace X ≤ seqSpace X := by
  apply iSup_le
  intro i
  apply measurable_iff_comap_le.mp
  apply measurable_of_Ioi
  intro x
  let p (n : ℕ) (u : Unit → ℝ) := min 1 (max 0 ((n:ℝ) * (u () - x)))
  have h (n : ℕ) : Cylinder X (fun a => p n (fun _ => X i a)) :=
    ⟨Unit,inferInstance,fun _ => i,p n,by unfold p; fun_prop,rfl⟩
  change SeqClosure X (yes (X i ⁻¹' Set.Ioi x))
  refine .limit (fun n => .base (h n)) ?_
  intro a
  apply tendsto_nhds_of_eventually_eq
  by_cases ha : x < X i a
  · have hl := tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr ha)
    filter_upwards [hl.eventually_ge_atTop 1] with n hn
    simp only [p,yes,Set.indicator_of_mem (show a ∈ X i ⁻¹' Set.Ioi x from ha)]
    exact min_eq_left (hn.trans (le_max_right _ _))
  · filter_upwards with n
    have hn := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n)
      (sub_nonpos.mpr (not_lt.mp ha))
    simp [p,yes,ha,max_eq_left hn]

/-- Boundedness is deliberately not built into SeqClosure. Clipping at the end
keeps the exact same uniform bound throughout the induction. -/
theorem seqClosure_of_measurable (hf : Measurable[obsSpace X] f) : SeqClosure X f := by
  let _ := obsSpace X
  have hs : StronglyMeasurable f := hf.stronglyMeasurable
  clear hf
  induction f, hs using StronglyMeasurable.induction with
  | @ind c s h =>
    have hh : SeqClosure X (yes s) := obsSpace_le X _ h
    have e : (s.indicator fun _ => c) = fun a => c * yes s a := by
      ext a
      by_cases hx : a ∈ s <;> simp [yes,hx]
    rw [e]
    exact hh.comp (p := fun t => c * t) (by fun_prop)
  | add _ _ _ _ ih jh => exact ih.binary jh (p := fun z => z.1+z.2) (by fun_prop)
  | lim _ _ ih h => exact .limit ih h

end Debye
