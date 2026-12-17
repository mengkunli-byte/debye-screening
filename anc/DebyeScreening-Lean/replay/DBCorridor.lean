import DBProjected
import DBTransverse
import DBRatioESEval

/-! Geometry of the four test corridors. They sit in the unit rows
and columns at offsets ±3; endpoint masses are measured at offsets
±6 along them. They need not be stitched into a Jordan circuit. -/
open Finset
open scoped Classical
noncomputable section
namespace Debye.Cross.Cordon
open RealBox Grid Transverse
abbrev Dir := Bool × Bool

def localTo (r : ℕ) (x y : Cell) : Prop :=
  x.1 ≤ y.1+r ∧ y.1 ≤ x.1+r ∧ x.2 ≤ y.2+r ∧ y.2 ≤ x.2+r

def level (t : Bool) (x y : Cell) :=
  if t then y.2 = x.2+3 else y.2+3 = x.2

def away (t : Bool) (x y : Cell) :=
  if t then x.2+4 < y.2 else y.2+4 < x.2

variable {m N n l : ℕ} {b a : Bool} {S : Finset (Site m × Site m)}
    {x y : Cell} {w v : ℕ → Site m} {i j : Site m}

def axes (a b : Bool) (i : Site m) := rotate a (rotate b (lattice i))
def units (a b : Bool) (N : ℕ) (i : Site m) := rotate a (project b N i)

lemma axes_proj (a b : Bool) (N : ℕ) (i : Site m) :
    units a b N i = ((axes a b i).1 / N, (axes a b i).2 / N) := by
  cases a <;> cases b <;> simp [units,project,axes,rotate,lattice,cellAt,axis]

lemma flip_edge {x y : Cell} (a : Bool) (h : Edge x y) : Edge (rotate a x) (rotate a y) := by
  cases a
  · exact h
  induction h with
  | right => exact .above _ _
  | above => exact .right _ _
  | symm _ ih => exact ih.symm

lemma axes_edge (a b : Bool) (h : Edge (lattice i) (lattice j)) :
    Edge (axes a b i) (axes a b j) := flip_edge a (flip_edge b h)

lemma axes_inj (a b : Bool) (h : axes a b i = axes a b j) : i = j := by
  cases a <;> cases b <;> simp [axes,rotate,lattice] at h <;>
    exact Prod.ext (Fin.ext (by tauto)) (Fin.ext (by tauto))

lemma LT₁ (h : (units a b N i).1 < (units a b N j).1) : (axes a b i).1 < (axes a b j).1 := by
  rw [axes_proj,axes_proj] at h
  exact lt_of_not_ge fun h' => h.not_ge (Nat.div_le_div_right h')

lemma LT₂ (h : (units a b N i).2 < (units a b N j).2) : (axes a b i).2 < (axes a b j).2 := by
  rw [axes_proj,axes_proj] at h
  exact lt_of_not_ge fun h' => h.not_ge (Nat.div_le_div_right h')

lemma exit (h : Walk (fun t => project b N (w t)) l) (hw : project b N (w 0) = x)
    (hf : ¬localTo 4 x (project b N (w l))) :
    ∃ k ≤ l, ∃ d : Dir, away d.2 (rotate d.1 x) (units d.1 b N (w k)) ∧
      ∀ j ≤ k, localTo 5 (rotate d.1 x) (units d.1 b N (w j)) := by
  have hp : ∃ k, ¬localTo 4 x (project b N (w k)) := ⟨l,hf⟩
  let k := Nat.find hp
  have hk : k ≤ l := Nat.find_min' hp hf
  have hn : ¬localTo 4 x (project b N (w k)) := Nat.find_spec hp
  have hj (j : ℕ) (hj : j ≤ k) : localTo 5 x (project b N (w j)) := by
    rcases j with _|j
    · rw [hw]; unfold localTo; omega
    · have hj' : localTo 4 x (project b N (w j)) :=
        not_not.mp (Nat.find_min hp (show j < k from hj))
      have he : Adj (project b N (w j)) (project b N (w (j+1))) := h j (by omega)
      unfold Adj at he
      unfold localTo at *
      omega
  have hd : ∃ d : Dir, away d.2 (rotate d.1 x) (units d.1 b N (w k)) := by
    unfold localTo at hn
    by_cases hp : (project b N (w k)).2+4 < x.2
    · exact ⟨(false,false),hp⟩
    by_cases hq : x.2+4 < (project b N (w k)).2
    · exact ⟨(false,true),hq⟩
    by_cases hr : (project b N (w k)).1+4 < x.1
    · exact ⟨(true,false),hr⟩
    exact ⟨(true,true),show x.1+4 < (project b N (w k)).1 by omega⟩
  obtain ⟨d,hd⟩ := hd
  refine ⟨k,hk,d,hd,fun j hu => ?_⟩
  have ht := hj j hu
  unfold units
  cases d.1
  · exact ht
  · exact ⟨ht.2.2.1,ht.2.2.2,ht.1,ht.2.1⟩

/-- The longitudinal support of a path is unrestricted. Any crossing
confined to the corridor contributes, which is enough for lower bounds. -/
def spans (b : Bool) (N : ℕ) (x : Cell) (d : Dir) (S : Finset (Site m × Site m))
    (i j : Site m) : Prop :=
  ∃ v : ℕ → Site m, ∃ n, v 0 = i ∧ v n = j ∧
    Chain S v n ∧ (∀ k < n, Edge (lattice (v k)) (lattice (v (k+1)))) ∧
    (units d.1 b N i).1 + 6 = (rotate d.1 x).1 ∧
    (units d.1 b N j).1 = (rotate d.1 x).1 + 6 ∧
    ∀ k ≤ n, level d.2 (rotate d.1 x) (units d.1 b N (v k))

lemma spans.mono {S' : Finset (Site m × Site m)} {d : Dir} (hs : S ⊆ S')
    (h : spans b N x d S i j) : spans b N x d S' i j := by
  obtain ⟨v,n,hi,hj,hw,hv⟩ := h
  exact ⟨v,n,hi,hj,fun k hk => (hw k hk).imp (fun he => hs he) (fun he => hs he),hv⟩

end Debye.Cross.Cordon
