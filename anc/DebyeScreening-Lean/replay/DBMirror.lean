import DBGrid

/-! Explicit disintegration of reflected Lebesgue coordinates on odd squares. -/
open MeasureTheory
noncomputable section
namespace Debye.Grid

variable {m n : ℕ}

def rev (i : Site n) : Site n := (i.1,i.2.rev)

@[simp] lemma rev_rev (i : Site n) : rev (rev i) = i := by simp [rev]

lemma rev_ht (i : Site n) : (rev i).2.val = n - (i.2.val+1) := Fin.val_rev _

def symm (n : ℕ) : Equiv.Perm (Site n) :=
  ⟨rev,rev,rev_rev,rev_rev⟩

abbrev Mid (m : ℕ) := {i : Site (2*m+1) // i.2.val = m}
abbrev Up (m : ℕ) := {i : Site (2*m+1) // m < i.2.val}

lemma rev_mid (i : Mid m) : rev i.val = i.val := by
  refine Prod.ext rfl ?_
  apply Fin.ext
  rw [rev_ht, i.property]; omega

lemma rev_up (i : Up m) : (rev i.val).2.val < m := by
  rw [rev_ht]
  have := i.property
  omega

def tag : Mid m ⊕ (Up m ⊕ Up m) → Site (2*m+1)
  | .inl x => x.val
  | .inr (.inl y) => y.val
  | .inr (.inr z) => rev z.val

theorem tag_bijective (m : ℕ) : Function.Bijective (tag (m:=m)) := by
  constructor
  · intro x y he
    rcases x with x|x|x <;> rcases y with y|y|y <;> simp only [tag] at he
    all_goals
      first
      | solve | exact congrArg Sum.inl (Subtype.ext he)
      | solve | exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext he))
      | solve | exact congrArg Sum.inr (congrArg Sum.inr
          (Subtype.ext ((Function.LeftInverse.injective rev_rev) he)))
      | have hx := x.property
        have hy := y.property
        have ha := congrArg (fun i => i.2.val) he
        try simp only [rev_ht] at ha
        omega
  · intro i
    rcases lt_trichotomy i.2.val m with h|h|h
    · exact ⟨.inr (.inr ⟨rev i,by rw [rev_ht]; omega⟩), rev_rev i⟩
    · exact ⟨.inl ⟨i,h⟩,rfl⟩
    · exact ⟨.inr (.inl ⟨i,h⟩),rfl⟩

abbrev Seam (m : ℕ) := Mid m → ℝ
abbrev Half (m : ℕ) := Up m → ℝ
abbrev Parts (m : ℕ) := Seam m × Half m × Half m

def pack (m : ℕ) : Parts m ≃ᵐ Heights (2*m+1) :=
  ((MeasurableEquiv.refl (Seam m)).prodCongr
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Up m ⊕ Up m => ℝ)).symm).trans
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Mid m ⊕ (Up m ⊕ Up m) => ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Equiv.ofBijective tag (tag_bijective m))))

theorem pack_mp (m : ℕ) : MeasurePreserving (pack m) volume volume := by
  have ha := measurePreserving_sumPiEquivProdPi (X:=fun _ => ℝ)
    (fun _ : Up m ⊕ Up m => (volume : Measure ℝ))
  have hb := measurePreserving_sumPiEquivProdPi (X:=fun _ => ℝ)
    (fun _ : Mid m ⊕ (Up m ⊕ Up m) => (volume : Measure ℝ))
  have hc := measurePreserving_piCongrLeft (α:=fun _ => ℝ)
    (fun _ => (volume : Measure ℝ)) (Equiv.ofBijective tag (tag_bijective m))
  exact (hc.comp (MeasurePreserving.symm _ hb)).comp
    ((MeasurePreserving.id (volume : Measure (Seam m))).prod (MeasurePreserving.symm _ ha))

lemma pack_tag (v : Parts m) (i : Mid m ⊕ (Up m ⊕ Up m)) :
    pack m v (tag i) = Sum.elim v.1 (Sum.elim v.2.1 v.2.2) i := by
  let e := Equiv.ofBijective tag (tag_bijective m)
  exact MeasurableEquiv.piCongrLeft_apply_apply e
    (β:=fun _ => ℝ) (Sum.elim v.1 (Sum.elim v.2.1 v.2.2)) i

@[simp] lemma pack_mid (v : Parts m) (i : Mid m) : pack m v i.val = v.1 i :=
  pack_tag v (.inl i)

@[simp] lemma pack_up (v : Parts m) (i : Up m) : pack m v i.val = v.2.1 i :=
  pack_tag v (.inr (.inl i))

@[simp] lemma pack_down (v : Parts m) (i : Up m) : pack m v (rev i.val) = v.2.2 i :=
  pack_tag v (.inr (.inr i))

lemma pack_swap (x : Seam m) (y z : Half m) :
    pack m (x,z,y) = pack m (x,y,z) ∘ rev := by
  funext j
  obtain ⟨i,rfl⟩ := (tag_bijective m).surjective j
  rcases i with i|i|i <;> simp [tag,rev_mid]

lemma pack_hi {i : Site (2*m+1)} (hi : m ≤ i.2.val)
    (x : Seam m) (y z w : Half m) :
    pack m (x,y,z) i = pack m (x,y,w) i := by
  obtain ⟨j,rfl⟩ := (tag_bijective m).surjective i
  rcases j with j|j|j
  · simp [tag]
  · simp [tag]
  · exact False.elim ((not_le.mpr (rev_up j)) hi)

lemma pack_lo {i : Site (2*m+1)} (hi : i.2.val ≤ m)
    (x : Seam m) (y z w : Half m) :
    pack m (x,y,z) i = pack m (x,w,z) i := by
  obtain ⟨j,rfl⟩ := (tag_bijective m).surjective i
  rcases j with j|j|j
  · simp [tag]
  · exact False.elim ((not_le.mpr j.property) hi)
  · simp [tag]

end Debye.Grid
