import DBRatioRimEffect
/-! Locality of Gaussian projection under arbitrary exterior bond deletion. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T H X Y : Finset ι} {B : RealBox ι}

open RealBox
variable {C : RealBox ι}

structure Focus (B C : RealBox ι) (I : Finset ι) : Prop where
  edge : ∀ e∈C.bonds,e.1∈I ∨ e.2∈I → e∈B.bonds
  sub : B.bonds ⊆ C.bonds
  mass : B.mass=C.mass
  coeff : B.K=C.K
  act : B.activity=C.activity

namespace Focus
variable (hf : Focus B C I)
include hf

omit [DecidableEq ι] [Fintype ι] in
lemma mono (hj : J⊆I) : Focus B C J :=
  {hf with edge := fun e he ht => hf.edge e he (ht.imp (@hj _) (@hj _))}

omit [Fintype ι] in
lemma g_mass (hk : 0 < B.K) (H : Finset ι) (i : ι) :
    (ground B H).mass i ≤ (ground C H).mass i := by
  simp only [ground,hf.mass,extra,hf.coeff]
  apply add_le_add_right
  apply sum_le_sum_of_subset_of_nonneg hf.sub
  intro e _ _
  rw [hf.coeff] at hk
  split_ifs <;> first | exact hk.le | exact le_rfl

omit [Fintype ι] in
lemma admit (h : Admits (ground B H) I) : Admits (ground C H) I := by
  have hk : 0 < B.K := h.1
  refine ⟨hk.trans_eq hf.coeff,fun i => (h.2.1 i).trans (hf.g_mass hk H i),?_⟩
  intro S hS hs he
  obtain ⟨i,hi,hp⟩ := h.2.2 S hS hs (fun e hu =>
    he e (mem_filter.mpr ⟨hf.sub (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩))
  exact ⟨i,hi,hp.trans_le (hf.g_mass hk H i)⟩

omit [DecidableEq ι] in
lemma polar (x y : ι → ℝ) (hy : ∀ i∉I,y i=0) :
    B.polar x y = C.polar x y := by
  simp only [RealBox.polar,hf.mass,hf.coeff]
  apply congrArg (_+·)
  refine sum_subset hf.sub fun e he hn => ?_
  have h1 : e.1 ∉ I := fun h1 => hn (hf.edge e he (.inl h1))
  have h2 : e.2 ∉ I := fun h2 => hn (hf.edge e he (.inr h2))
  simp [hy _ h1,hy _ h2]

lemma g_polar (H : Finset ι) (x y : ι → ℝ) (hy : ∀ i∉I,y i=0) :
    (ground B H).polar x y = (ground C H).polar x y := by
  rw [polar_ground,polar_ground,hf.polar _ _ (by
    intro i hi; simp [wipe,hy i hi])]

lemma q (H : Finset ι) (x : ι → ℝ) (hx : ∀ i∉I,x i=0) :
    (ground B H).q x = (ground C H).q x := by
  rw [←polar_diag,←polar_diag,hf.g_polar _ _ _ hx]

lemma ext (h : Admits (ground B H) I) (x : ι → ℝ) :
    extension (ground B H) I x = extension (ground C H) I x := by
  refine Eq.trans ?_ (ext_eq (hf.admit h) (x:=extension (ground B H) I x)
    (y:=x) (fun i hi => ext_out (ground B H) I x i hi))
  exact (ext_exact (hf.admit h) _ (fun v hv => by
    rw [←hf.g_polar H _ v hv,ext_test h x v hv])).symm

end Focus
end Debye.Pins
