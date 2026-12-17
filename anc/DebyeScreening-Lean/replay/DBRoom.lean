import DBFreePlace
import DBMeshGuard

/-! Place a box of radius 24 coarse units around the lower corner
of a tested cell. Its tested 7-by-7 collar lies within radius 4.
All these are honest subboxes; no wrapping at any ambient wall. -/
open Finset
open scoped Classical
noncomputable section
namespace Debye.Cross
open Grid

abbrev side (R : ℕ) := 48*R+1
def inner (R : ℕ) : Cell := (24*R,24*R)

structure Room (d R n : ℕ) : Prop where
  pos : 0 < R
  space : n*R + 51*R ≤ d

variable {d R n s N : ℕ} {Q : Square} {x y : Cell}

lemma Fit.room_for (h : Fit s n Q) (hN : 0 < N) :
    Room (order Q N) (s*N) n := by
  refine ⟨Nat.mul_pos h.scale hN,?_⟩
  have he := h.room hN
  simp only [origin] at he
  omega

namespace Room
variable (h : Room d R n)

include h in
lemma index_ok {x : ℕ} (hx : x ≤ n) (i : Fin (side R)) :
    R+x*R+i.val < d := by
  have := h.space
  have := h.pos
  have := Nat.mul_le_mul_right R hx
  have hh := i.isLt
  unfold side at hh
  omega

def index (hx : x ∈ square n) : Site (side R) ↪ Site d where
  toFun i :=
    (⟨R+x.1*R+i.1.val,h.index_ok ((square_mem _ _).mp hx).1 _⟩,
     ⟨R+x.2*R+i.2.val,h.index_ok ((square_mem _ _).mp hx).2 _⟩)
  inj' := by
    intro i j he
    have ha := congrArg (fun e : Site d => e.1.val) he
    have hb := congrArg (fun e : Site d => e.2.val) he
    dsimp at ha hb
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

lemma fst_val (hx : x ∈ square n) (i : Site (side R)) :
    (h.index hx i).1.val = R+x.1*R+i.1.val := rfl

lemma snd_val (hx : x ∈ square n) (i : Site (side R)) :
    (h.index hx i).2.val = R+x.2*R+i.2.val := rfl

lemma index_dist (hx : x ∈ square n) (i j : Site (side R)) :
    dist (lattice (h.index hx i)) (lattice (h.index hx j)) = dist (lattice i) (lattice j) := by
  simp only [dist,fst_val,snd_val,Nat.cast_add,add_sub_add_left_eq_sub]

lemma index_collar (hx : x ∈ square n) (i : Site (side R)) :
    collar (origin R) R x (lattice (h.index hx i)) ↔
    collar (inner R) R (0,0) (lattice i) := by
  simp only [fst_val,snd_val,collar,inner,origin]
  omega

lemma index_core (hx : x ∈ square n) :
    core d (origin R) R x ⊆ univ.map (h.index hx) := by
  intro i hi
  have hg := (mem_filter.mp hi).2
  simp only [collar,origin] at hg
  refine mem_map.mpr ⟨(⟨i.1.val-(R+x.1*R),by unfold side; omega⟩,
    ⟨i.2.val-(R+x.2*R),by unfold side; omega⟩),mem_univ _,?_⟩
  apply Prod.ext <;> apply Fin.ext <;> simp only [fst_val,snd_val] <;> omega

lemma index_separate (hx : x ∈ square n) (hy : y ∈ square n) (hf : far x y) :
    Disjoint (univ.map (h.index hx)) (univ.map (h.index hy)) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨a,_,ha⟩ := mem_map.mp hi
  obtain ⟨b,_,hb⟩ := mem_map.mp hj
  have hi₁ := congrArg (fun e : Site d => e.1.val) (ha.trans hb.symm)
  have hi₂ := congrArg (fun e : Site d => e.2.val) (ha.trans hb.symm)
  simp only [fst_val,snd_val] at hi₁ hi₂
  have hp := h.pos
  have ha₁ := a.1.isLt
  have ha₂ := a.2.isLt
  have hb₁ := b.1.isLt
  have hb₂ := b.2.isLt
  simp only [side] at ha₁ ha₂ hb₁ hb₂
  rcases hf with hf|hf|hf|hf <;>
    have hh := Nat.mul_le_mul_right R hf <;> rw [add_mul] at hh <;> omega

def pairIndex (hx : x ∈ square n) :
    Site (side R) × Site (side R) ↪ Site d × Site d where
  toFun e := (h.index hx e.1, h.index hx e.2)
  inj' := by
    intro i j he
    exact Prod.ext ((h.index hx).injective (congrArg Prod.fst he))
      ((h.index hx).injective (congrArg Prod.snd he))

lemma index_step (hx : x ∈ square n) (i j : Site (side R)) :
    Grid.step (h.index hx i) (h.index hx j) ↔ Grid.step i j := by
  simp only [Grid.step,fst_val,snd_val]
  omega

end Room
end Debye.Cross
