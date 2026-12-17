import DBPinIslands

/-! Cutting down to disjoint boxes, with isolated unused Gaussian-periodic sites. -/
open Finset MeasureTheory
noncomputable section
namespace Debye.Pins
open RealBox

variable {ι κ : Type} [DecidableEq ι] [Fintype ι] {A B C : RealBox ι}
    {D : κ → Finset ι} {U : Finset κ} {S T H : Finset ι}

structure Warm (B : RealBox ι) : Prop where
  stiffness : 0 < B.K
  mass : ∀ i,0 < B.mass i
  pos : ∀ i,0 ≤ B.activity i

omit [DecidableEq ι] [Fintype ι] in
theorem Warm.ground (h : Warm B) : B.Grounded := positive_mass _ h.stiffness h.mass

def within (B : RealBox ι) (D : Finset ι) : RealBox ι :=
  {B with bonds := B.bonds.filter (fun e => e.1 ∈ D ∧ e.2 ∈ D)}

def tiles (B : RealBox ι) (U : Finset κ) (D : κ → Finset ι) : RealBox ι :=
  {B with bonds := B.bonds.filter (fun e => ∃ i ∈ U, e.1 ∈ D i ∧ e.2 ∈ D i)}

omit [Fintype ι] in
lemma Warm.within (h : Warm B) (I : Finset ι) : Warm (Pins.within B I) :=
  ⟨h.stiffness,h.mass,h.pos⟩

omit [Fintype ι] in
lemma Warm.tiles (h : Warm B) (U : Finset κ) (D : κ → Finset ι) :
    Warm (Pins.tiles B U D) := ⟨h.stiffness,h.mass,h.pos⟩

theorem Warm.restore (h : Warm B) (U : Finset κ) (D : κ → Finset ι) :
    Restore (Pins.tiles B U D) B :=
  restore_of (h.tiles U D).ground h.ground h.pos rfl rfl (filter_subset _ _) (fun _ => le_rfl)

lemma isolates_within (B : RealBox ι) (S : Finset ι) : Isolates (within B S) univ S := by
  refine ⟨subset_univ _,disjoint_sdiff,?_,?_⟩
  · exact fun e he _ hn => (mem_sdiff.mp hn).2 (mem_filter.mp he).2.2
  · exact fun e he _ hn => (mem_sdiff.mp hn).2 (mem_filter.mp he).2.1

lemma islands_tiles (B : RealBox ι) (hp : ∀ i ∈ U,∀ j ∈ U,i ≠ j → Disjoint (D i) (D j)) :
    Islands (tiles B U D) univ U D := by
  refine ⟨fun i hi => ⟨subset_univ _,disjoint_sdiff,?_,?_⟩,hp⟩
  · intro e he hu hv
    obtain ⟨j,hj,h₁,h₂⟩ := (mem_filter.mp he).2
    by_cases h : i = j
    · exact (mem_sdiff.mp hv).2 (h.symm ▸ h₂)
    exact disjoint_left.mp (hp i hi j hj h) hu h₁
  · intro e he hu hv
    obtain ⟨j,hj,h₁,h₂⟩ := (mem_filter.mp he).2
    by_cases h : i = j
    · exact (mem_sdiff.mp hv).2 (h.symm ▸ h₁)
    exact disjoint_left.mp (hp i hi j hj h) hu h₂

def SameOn (A B : RealBox ι) (S : Finset ι) : Prop :=
  ∀ (T : Finset ι),T ⊆ S → ∀ x,A.weight (put T x) = B.weight (put T x)

lemma SameOn.fibre_eq (h : SameOn A B S) (ht : T ⊆ S) : fibre A T 0 = fibre B T 0 := by
  simp only [fibre,zero_add,h _ ht]

lemma SameOn.rat_eq (h : SameOn A B S) (T : Finset ι) : rat A S T = rat B S T := by
  rw [rat,rat,h.fibre_eq sdiff_subset,h.fibre_eq (Subset.refl _)]

lemma SameOn.probe_eq (h : SameOn A B S) (F : (ι → ℝ) → ℝ) :
    probe A S F = probe B S F := by
  rw [probe,probe,h.fibre_eq (Subset.refl _)]
  simp only [h _ (Subset.refl _)]

lemma same_cut (B : RealBox ι) (T : Finset ι) (hs : S ⊆ T)
    (h : ∀ e ∈ B.bonds,(e.1 ∈ S → e.2 ∈ T) ∧ (e.2 ∈ S → e.1 ∈ T)) :
    SameOn B (within B T) S := by
  intro L hl x
  have hf : (within B T).bonds ⊆ B.bonds := filter_subset _ _
  have hg : (within B T).q (put L x) = B.q (put L x) := by
    unfold q
    congr 1
    exact sum_subset hf (fun e he hn => by
      have hu : e.1 ∉ L :=
        fun hi => hn (mem_filter.mpr ⟨he,hs (hl hi),(h e he).1 (hl hi)⟩)
      have hv : e.2 ∉ L :=
        fun hi => hn (mem_filter.mpr ⟨he,(h e he).2 (hl hi),hs (hl hi)⟩)
      simp [put_not x hu,put_not x hv])
  rw [weight,weight,hg]
  rfl

lemma same_tile (B : RealBox ι)
    (hp : ∀ i ∈ U,∀ j ∈ U,i ≠ j → Disjoint (D i) (D j)) (i : κ) (hi : i ∈ U) :
    SameOn (tiles B U D) (within B (D i)) (D i) := by
  have he : within (tiles B U D) (D i) = within B (D i) := by
    have ha : (within (tiles B U D) (D i)).bonds = (within B (D i)).bonds := by
      ext e
      simp only [within,tiles,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,i,hi,h.2⟩,h.2⟩⟩
    unfold within tiles at *
    simp only at ha
    rw [ha]
  rw [← he]
  apply same_cut _ _ (Subset.refl _)
  intro e he'
  have h := ((islands_tiles B hp).iso i hi).split
  exact ⟨fun hx => Classical.byContradiction fun hn => h.no e he' hx (mem_sdiff.mpr ⟨mem_univ _,hn⟩),
    fun hy => Classical.byContradiction fun hn => h.rev e he' hy (mem_sdiff.mpr ⟨mem_univ _,hn⟩)⟩

end Debye.Pins
