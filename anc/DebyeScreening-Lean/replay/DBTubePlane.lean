import DBTubeRecip
import DBRatioLap
/-! A fixed-aspect 13-by-1 rectangle with genuinely grounded transverse
and longitudinal outer boundaries. Coordinates in its stencil are 1-based. -/
open MeasureTheory Finset Real
open scoped Classical
noncomputable section
namespace Debye.Tube
open Grid Grid.Poisson RealBox

abbrev Tiles (N : ℕ) := Fin 13 × Site N
variable {N : ℕ}

def pt (i : Tiles N) : Point :=
  ((i.1.val:ℤ)*N + i.2.1.val + 1, (i.2.2.val:ℤ) + 1)

lemma pt_bounds (i : Tiles N) :
    1 ≤ (pt i).1 ∧ (pt i).1 ≤ 13*N ∧ 1 ≤ (pt i).2 ∧ (pt i).2 ≤ N := by
  have ht : (i.1.val:ℤ)*N ≤ 12*N := by
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have hg : 0 ≤ (i.1.val:ℤ)*N := by positivity
  simp only [pt]
  omega

lemma pt_first_lt {i j : Tiles N} (h : i.1 < j.1) :
    (pt i).1 < (pt j).1 := by
  have ht : ((i.1.val:ℤ)+1)*N ≤ (j.1.val:ℤ)*N := by
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  rw [add_mul,one_mul] at ht
  simp only [pt]
  omega

lemma pt_inj : Function.Injective (@pt N) := by
  intro i j h
  have hd : i.1=j.1 := le_antisymm
    (not_lt.mp fun hh => (pt_first_lt hh).ne (congrArg Prod.fst h.symm))
    (not_lt.mp fun hh => (pt_first_lt hh).ne (congrArg Prod.fst h))
  simp only [pt,hd,Prod.ext_iff] at h
  exact Prod.ext hd (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

def domain (N : ℕ) := univ.image (@pt N)

lemma pt_mem (i : Tiles N) : pt i ∈ domain N := mem_image.mpr ⟨i,mem_univ _,rfl⟩

lemma mem_domain {z : Point} :
    z ∈ domain N ↔ 1 ≤ z.1 ∧ z.1 ≤ 13*N ∧ 1 ≤ z.2 ∧ z.2 ≤ N := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact pt_bounds i
  intro h
  have hn : 0<N := by omega
  let x := z.1.toNat-1
  have hx : x/N < 13 := (Nat.div_lt_iff_lt_mul hn).mpr (by dsimp [x];omega)
  let i : Tiles N :=
    (⟨x/N,hx⟩,⟨x%N,Nat.mod_lt x hn⟩,⟨z.2.toNat-1,by omega⟩)
  have he : (↑(x/N):ℤ)*N + (x%N:ℕ) = x := by
    exact_mod_cast (Nat.div_add_mod' x N)
  refine mem_image.mpr ⟨i,mem_univ _,?_⟩
  apply Prod.ext
  · simp only [pt,i,he]
    dsimp [x]
    omega
  · simp only [pt,i]
    omega

lemma pt_last (i : Tiles N) : 12*(N:ℤ)+1 ≤ (pt i).1 ↔ i.1=12 := by
  constructor
  · intro h
    by_contra hh
    have ht : (i.1.val:ℤ)*N ≤ 11*N := by
      exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
    simp only [pt] at h
    omega
  intro h
  simp only [pt,h]
  norm_num

lemma pt_head (i : Site N) : pt (0,i) = ((i.1.val:ℤ)+1,(i.2.val:ℤ)+1) := by simp [pt]

variable {ι : Type} [Fintype ι] {B : RealBox ι} {I : ι → Prop}
  {e : Tiles N ≃ Subtype I} {τ d : ℝ}

def extField (e : Tiles N ≃ Subtype I) (x : InPatch I) (p : Point) :=
  ∑ i,if p = pt i then x (e i) else 0

omit [Fintype ι] in
@[simp] lemma ext_at (e : Tiles N ≃ Subtype I) (x : InPatch I) (i : Tiles N) :
    extField e x (pt i) = x (e i) := by simp [extField,pt_inj.eq_iff]

omit [Fintype ι] in
lemma ext_off (e : Tiles N ≃ Subtype I) (x : InPatch I) {p : Point} (hp : p ∉ domain N) :
    extField e x p = 0 := by
  have hh (i : Tiles N) : p ≠ pt i := fun h => hp (h.symm ▸ pt_mem i)
  simp [extField,hh]

def Model (B : RealBox ι) (I : ι → Prop) (d τ : ℝ) (e : Tiles N ≃ Subtype I) : Prop :=
  ∀ u v : InPatch I, form B I u v =
    ∑ i : Tiles N,(τ * u (e i) + stiffness d * lap (extField e u) (pt i))*v (e i)

def lift (e : Tiles N ≃ Subtype I) (j : Fin 13) (v : Heights N) : InPatch I :=
  fun y => if (e.symm y).1=j then v (e.symm y).2 else 0

omit [Fintype ι] in
lemma lift_at (e : Tiles N ≃ Subtype I) (j : Fin 13) (v : Heights N) (i : Tiles N) :
    lift e j v (e i) = if i.1=j then v i.2 else 0 := by simp [lift]

omit [Fintype ι] in
lemma lift_apply (e : Tiles N ≃ Subtype I) (j : Fin 13) (v : Heights N) (i : Site N) :
    lift e j v (e (j,i)) = v i := by simp [lift]

def corner (N : ℕ) (j : Fin 13) : Point := ((j.val:ℤ)*N+1,1)

lemma pt_shift (j : Fin 13) (i : Site N) :
    pt (j,i) - corner N j = node i := by
  simp only [pt,corner,node,Prod.mk_sub_mk]
  apply Prod.ext <;> simp only <;> ring

omit [Fintype ι] in
lemma ext_lift (e : Tiles N ≃ Subtype I) (j : Fin 13) (v : Heights N) (p : Point) :
    extField e (lift e j v) p = zeroExt v (p - corner N j) := by
  rw [extField,Fintype.sum_prod_type,sum_eq_single_of_mem j (mem_univ _)]
  · apply sum_congr rfl
    intro i _
    simp only [lift_apply,←pt_shift j i,sub_left_inj]
  intro k _ hk
  simp [lift_at,hk]

omit [Fintype ι] in
lemma lap_lift (e : Tiles N ≃ Subtype I) (j : Fin 13) (v : Heights N) (i : Site N) :
    lap (extField e (lift e j v)) (pt (j,i)) = lap (zeroExt v) (node i) := by
  simp only [lap,four,ext_lift,←pt_shift j i,pt,corner,Prod.mk_sub_mk]
  ring_nf

theorem Model.fits (hm : Model B I d τ e) (ht : τ ≤ (mesh N)^2) (j : Fin 13) :
    Fits B I d (fun i=>e (j,i)) := by
  intro v _
  refine ⟨lift e j v,lift_apply e j v,?_⟩
  rw [←form_diag,hm,Fintype.sum_prod_type,sum_eq_single_of_mem j (mem_univ _)]
  · simp only [lift_apply,lap_lift,add_mul,sum_add_distrib,mul_assoc,←sq,←mul_sum]
    rw [←RealBox.polar_diag,polar_lap,add_comm]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (sum_nonneg fun _ _=>sq_nonneg _))
  intro k _ hk
  simp [lift_at,hk]
end Debye.Tube
