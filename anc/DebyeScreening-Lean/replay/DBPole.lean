import DBBracket
import DBPotAsymptotic
import DBGreenProbe

/-! # Splicing a moving lattice pole to a fixed smooth annulus -/
open MeasureTheory Finset Filter Topology Real
noncomputable section
namespace Debye.Grid

abbrev Row (q : Square) (N : ℕ) := Site (order q N)
abbrev loc (q : Square) (N : ℕ) := location (n:=order q N) q.center (mesh N)
abbrev sampleAt (q : Square) (N : ℕ) := pick (n:=order q N) q.center (mesh N)

def tracks (q : Square) (x : Plane) (p : ∀ N, Row q N) : Prop :=
  ∀ᶠ N in atTop, x ∈ cell q.center (mesh N) (p N)

def dx {n : ℕ} (p i : Site n) : ℤ := (i.1.val:ℤ)-p.1.val
def dy {n : ℕ} (p i : Site n) : ℤ := (i.2.val:ℤ)-p.2.val

def kernelAt {n : ℕ} (a : ℝ) (p : Site n) (i : Site n) :=
  -Pot.physical a (dx p i) (dy p i)

variable {n N : ℕ} {q : Square} {x : Plane} {R : ℝ} {p : ∀ N, Row q N}

lemma dx_mul (o : Plane) (a : ℝ) (p i : Site n) :
    a * (dx p i : ℝ) = (location o a i).1 - (location o a p).1 := by
  simp only [dx,Int.cast_sub,Int.cast_natCast,location]; ring

lemma dy_mul (o : Plane) (a : ℝ) (p i : Site n) :
    a * (dy p i : ℝ) = (location o a i).2 - (location o a p).2 := by
  simp only [dy,Int.cast_sub,Int.cast_natCast,location]; ring

@[simp] lemma kernelAt_diag (a : ℝ) (z : Site n) :
    kernelAt a z z = Pot.drift - log a := by simp [kernelAt,dx,dy]

lemma kernelAt_lap (a : ℝ) (z : Site n) {i : Site n} (hi : groundedEnds i = 0) :
    Δ0 (kernelAt a z) i = if i=z then 2*π else 0 := by
  obtain ⟨E,W,U,S,⟨hE,hE'⟩,⟨hW,hW'⟩,⟨hU,hU'⟩,⟨hS,hS'⟩,hl⟩ :=
    inside4 hi (kernelAt a z)
  have he : dx z E = dx z i+1 ∧ dy z E = dy z i := by unfold dx dy; omega
  have hw : dx z W = dx z i-1 ∧ dy z W = dy z i := by unfold dx dy; omega
  have hu : dx z U = dx z i ∧ dy z U = dy z i+1 := by unfold dx dy; omega
  have hs : dx z S = dx z i ∧ dy z S = dy z i-1 := by unfold dx dy; omega
  have hz : dx z i=0 ∧ dy z i=0 ↔ i=z := by
    simp only [dx,dy,Prod.ext_iff,Fin.ext_iff]; omega
  have h := Pot.physical_lap a (dx z i) (dy z i)
  simp only [hl,kernelAt,he.1,he.2,hw.1,hw.2,hu.1,hu.2,hs.1,hs.2,Int.cast_add,
    Int.cast_one,Int.cast_sub] -- cast_sub changes dx only after unfolding
  simp only [hz] at h
  split
  next h' => rw [ite_eq_left h'] at h; linarith only [h]
  next h' => rw [ite_eq_right h'] at h; linarith only [h]

lemma kernelAt_weak (a : ℝ) (z : Site n) (χ u : Heights n)
    (hχ : ∀ i, groundedEnds i ≠ 0 → χ i = 0) (h₁ : χ z = 1) :
    form (kernelAt a z) (χ*u) = 2*π*u z := by
  rw [Δ0_pair,sum_eq_single_of_mem z (mem_univ z)]
  · rw [kernelAt_lap a z (by by_contra h; simp [hχ _ h] at h₁),ite_eq_left rfl,
      Pi.mul_apply,h₁,one_mul]
  · intro i _ hi
    by_cases hw : groundedEnds i = 0
    · rw [kernelAt_lap a z hw,ite_eq_right hi,zero_mul]
    · rw [Pi.mul_apply,hχ i hw,zero_mul,mul_zero]

open Radial

lemma sep_bound (x y : Plane) : sep x y ≤ 2*dist x y := by
  rw [dist_eq_norm,sep]
  have hu : |x.1-y.1| ≤ ‖x-y‖ := by simp [Prod.norm_def]
  have hv : |x.2-y.2| ≤ ‖x-y‖ := by simp [Prod.norm_def]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith [sq_le_sq.mpr (hu.trans (le_abs_self _)), sq_le_sq.mpr (hv.trans (le_abs_self _))]

lemma tracks.approach (hp : tracks q x p) :
    Tendsto (fun N => loc q N (p N)) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  exact (hp.and (mesh_zero.eventually (gt_mem_nhds hε))).mono
    (fun _ h => (cell_close _ _ h.1).trans h.2)

lemma sep_bond (o : Plane) {a : ℝ} (ha : 0 < a) {i j : Site n}
    (h : step i j ∨ step j i) : sep (location o a i) (location o a j) ≤ 2*a := by
  refine le_trans (sep_bound _ _) (le_of_eq ?_)
  rw [dist_eq_norm]
  rcases h with h|h
  · rw [norm_sub_rev,bond_norm o ha h]
  · rw [bond_norm o ha h]

lemma smooth_wall (f : Test) (hf : tsupport f.1 ⊆ q.inside) :
    ∀ᶠ N in atTop, ∀ i : Row q N, groundedEnds i ≠ 0 → sampleAt q N f i = 0 :=
  (wall_neighbourhood hf).mono fun _ h i he => (h i he).1

end Debye.Grid

namespace Debye.GreenCut
open Grid Radial
variable {q : Square} {x : Plane} {R : ℝ} {p : ∀ N, Row q N}
variable (C : GreenCut x R)

def χd (q : Square) (N : ℕ) := sampleAt q N C.χ
def Ld (q : Square) (N : ℕ) := sampleAt q N C.L

def Td (q : Square) (N : ℕ) (z : Row q N) : Heights (order q N) :=
  C.χd q N * kernelAt (mesh N) z

lemma χd_wall (hx : x ∈ q.core R) : ∀ᶠ N in atTop, ∀ i,
    groundedEnds i ≠ 0 → C.χd q N i = 0 :=
  smooth_wall _ (C.χ_support.trans (support_ball hx))

lemma χd_top (hp : tracks q x p) : ∀ᶠ N in atTop, C.χd q N (p N)=1 := by
  have h := (sep_cont x).continuousAt.tendsto.comp hp.approach
  filter_upwards [h.eventually (ge_mem_nhds
    (show sep x x < R/2 by simp [sep,C.pos]))] with N hN
  exact C.top _ hN

lemma χd_touch {N : ℕ} (ha : mesh N < R/12) (ha' : 0 < mesh N)
    {i : Row q N} (h : Touch (C.χd q N) i) :
    R/3 ≤ sep (loc q N i) x ∧ sep (loc q N i) x ≤ 2*R := by
  obtain ⟨j,hj,hh⟩ := h
  have he := sep_bond q.center ha' hj
  have h₁ := sep_tri (loc q N j) (loc q N i) x
  rw [sep_symm _ (loc q N i)] at h₁
  have h₂ := sep_tri (loc q N i) (loc q N j) x
  change C.χ.1 (loc q N i) ≠ C.χ.1 (loc q N j) at hh
  constructor
  · by_contra! hu
    apply hh; rw [C.top _ (by linarith [C.pos]), C.top _ (by linarith)]
  · by_contra! hu
    apply hh; rw [C.base _ (by linarith [C.pos]), C.base _ (by linarith)]

end Debye.GreenCut
