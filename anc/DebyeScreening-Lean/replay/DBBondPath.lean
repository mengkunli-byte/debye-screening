import DBGrid
import DBRatioConnect
import DBPlateau

/-!
# From stable cuts of the actual bond set to ordered open paths

Each open undirected edge is stored in the one orientation supplied by
the physical grid. A path can retrace itself and can have length zero.
-/
noncomputable section
open Finset
namespace Debye.RealBox
variable {ι : Type} {S : Finset (ι × ι)} {w : ℕ → ι} {l : ℕ}

def Link (S : Finset (ι × ι)) (i j : ι) := (i,j) ∈ S ∨ (j,i) ∈ S

lemma Link.rev {i j : ι} (h : Link S i j) : Link S j i := h.symm

def Chain (S : Finset (ι × ι)) (w : ℕ → ι) (l : ℕ) :=
  ∀ t < l, Link S (w t) (w (t+1))

def Reached (S : Finset (ι × ι)) (a : ι → ℝ) (x : ι) :=
  ∃ w : ℕ → ι, ∃ l : ℕ, a (w 0) ≠ 0 ∧ Chain S w l ∧ w l = x

lemma Reached.more {a : ι → ℝ} {x y : ι} (hx : Reached S a x) (h : Link S x y) :
    Reached S a y := by
  obtain ⟨w,l,ha,hw,rfl⟩ := hx
  let v := fun i => if i ≤ l then w i else y
  refine ⟨v,l+1,by simpa [v] using ha,?_,by simp [v]⟩
  intro i hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h'
  · simpa [v] using h
  · simpa [v,h'.le,h'] using hw i h'

lemma Chain.along {I : ι → Prop} (h : Chain S w l) (hs : Stable S I) (hi : I (w 0)) :
    ∀ t ≤ l, I (w t) := by
  intro t ht
  induction t with
  | zero => exact hi
  | succ t ih =>
    rcases h t ht with he|he
    · exact (hs _ he).mp (ih (by omega))
    · exact (hs _ he).mpr (ih (by omega))

theorem connected_iff_chain (a b : ι → ℝ) (S : Finset (ι × ι)) :
    connected a b S ↔
      ∃ w : ℕ → ι, ∃ l, a (w 0) ≠ 0 ∧ Chain S w l ∧ b (w l) ≠ 0 := by
  constructor
  · intro hc
    by_contra hn
    refine hc ⟨Reached S a,?_,?_,?_⟩
    · exact fun e he => ⟨fun h => h.more (Or.inl he),fun h => h.more (Or.inr he)⟩
    · intro i hi
      by_contra ha
      exact hi ⟨fun _ => i,0,ha,fun _ ht => by omega,rfl⟩
    · rintro i ⟨w,l,ha,hw,rfl⟩
      by_contra hb
      exact hn ⟨w,l,ha,hw,hb⟩
  · rintro ⟨w,l,ha,hw,hb⟩ ⟨I,hs,h₁,h₂⟩
    have hi : I (w 0) := by by_contra hi; exact ha (h₁ _ hi)
    exact hb (h₂ _ (hw.along hs hi l le_rfl))

lemma Chain.crop (h : Chain S w l) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ l) :
    Chain S (fun t => w (i+t)) (j-i) := by
  intro t ht
  exact h (i+t) (by omega)

end Debye.RealBox

namespace Debye.Cross
open RealBox

abbrev lattice {d : ℕ} (i : Grid.Site d) : Cell := (i.1.val,i.2.val)

variable {d R : ℕ} {S : Finset (Grid.Site d × Grid.Site d)}
  {w : ℕ → Grid.Site d} {l : ℕ}

lemma grid_edge {i j : Grid.Site d} (h : Grid.step i j) : Edge (lattice i) (lattice j) := by
  unfold lattice
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [← h₁, ← h₂]
    exact .right _ _
  · rw [← h₁, ← h₂]
    exact .above _ _

lemma chain_walk (hS : S ⊆ Grid.bonds d) (hw : Chain S w l) :
    ∀ i < l, Edge (lattice (w i)) (lattice (w (i+1))) := by
  intro i hi
  rcases hw i hi with he|he
  · exact grid_edge ((Grid.mem_bonds _).mp (hS he))
  · exact (grid_edge ((Grid.mem_bonds _).mp (hS he))).symm

lemma chain_stars (hS : S ⊆ Grid.bonds d) (hw : Chain S w l) :
    Walk (fun i => lattice (w i)) l := fun i hi => (chain_walk hS hw i hi).adj

def block (R : ℕ) (x : Cell) : Cell := (x.1/R,x.2/R)

lemma div_step (h : 0 < R) (i : ℕ) : (i+1)/R = i/R ∨ (i+1)/R = i/R+1 := by
  have h₁ : i/R ≤ (i+1)/R := Nat.div_le_div_right (Nat.le_succ i)
  have h₂ : (i+1)/R < (i/R+1)+1 := by
    rw [Nat.div_lt_iff_lt_mul h,add_mul,one_mul,mul_comm (i/R+1)]
    have := Nat.lt_mul_div_succ i h
    omega
  omega

lemma Edge.block_step {x y : Cell} (h : Edge x y) (hR : 0 < R) :
    block R x = block R y ∨ Edge (block R x) (block R y) := by
  induction h with
  | right i j =>
    simp only [block]
    rcases div_step hR i with ht|ht
    · exact Or.inl (by rw [ht])
    · rw [ht]; exact Or.inr (.right _ _)
  | above i j =>
    simp only [block]
    rcases div_step hR j with ht|ht
    · exact Or.inl (by rw [ht])
    · rw [ht]; exact Or.inr (.above _ _)
  | symm _ ih => exact ih.imp Eq.symm Edge.symm

end Debye.Cross
