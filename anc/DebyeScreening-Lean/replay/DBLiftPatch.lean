import DBLiftMoments
import DBWaveLocal

/-! Lift increments depend on height differences in explicitly bounded patches. -/
noncomputable section
open Finset MeasureTheory Filter
namespace Debye.Lift
open Grid Shell
variable {n k m : ℕ} {p : Site k → Site n}

lemma along_line (g : Fin k → Site n)
    (hs : ∀ i j : Fin k, i.val + 1 = j.val → shellIdx (g i) (g j) ≤ m)
    (i j : Fin k) : shellIdx (g i) (g j) ≤ m * Nat.dist i.val j.val := by
  have ht (a b : Fin k) (hab : a.val ≤ b.val) :
      shellIdx (g a) (g b) ≤ m * (b.val-a.val) := by
    let A : Axis k := ⟨a,b,hab⟩
    apply A.run (fun x => shellIdx (g a) (g x) ≤ m*(x.val-a.val)) _ _ b A.right
    · simp [A,shellIdx,Nat.dist]
    · intro u v hu _ he hh
      have he' : v.val-a.val = u.val-a.val+1 := by
        have hx : a.val ≤ u.val := hu.1
        omega
      rw [he',mul_add,mul_one]
      exact (shell_tri (g a) (g u) (g v)).trans (Nat.add_le_add hh (hs _ _ he))
  rcases le_total i.val j.val with h|h
  · exact (ht i j h).trans (Nat.mul_le_mul_left _ (by unfold Nat.dist; omega))
  · rw [shell_comm]
    exact (ht j i h).trans (Nat.mul_le_mul_left _ (by unfold Nat.dist; omega))

lemma patch_dist (hs : ∀ e ∈ bonds k,shellIdx (p e.1) (p e.2) ≤ m)
    {i j : Site k} {l : ℕ} (h : Near l (cell i) (cell j)) :
    shellIdx (p i) (p j) ≤ m*(2*l) := by
  have hu := along_line (m:=m) (fun x => p (x,i.2))
    (fun a b he => hs ((a,i.2),(b,i.2)) ((mem_bonds _).mpr (Or.inl ⟨he,rfl⟩))) i.1 j.1
  have hv := along_line (m:=m) (fun y => p (j.1,y))
    (fun a b he => hs ((j.1,a),(j.1,b)) ((mem_bonds _).mpr (Or.inr ⟨rfl,he⟩))) i.2 j.2
  refine le_trans (shell_tri _ (p (j.1,i.2)) _) (le_trans (Nat.add_le_add hu hv) ?_)
  rw [←mul_add]
  apply Nat.mul_le_mul_left
  simp only [Near,cell] at h
  unfold Nat.dist
  omega

variable {d : Heights n → Data k}

def increment (d : Data k) (i : Site k) (l : ℕ) : ℝ :=
  (Rl d i (l+1):ℝ)-Rl d i l

lemma increments_sum (d : Data k) (i : Site k) :
    ∑ l ∈ range k, increment d i l = (R d i:ℝ) := by
  unfold increment R
  rw [sum_range_sub (fun l => (Rl d i l : ℝ)),Rl_zero,Int.cast_zero,sub_zero]

lemma patch_lift (hs : ∀ e ∈ bonds k,shellIdx (p e.1) (p e.2) ≤ m)
    (hl : ∀ e ∈ bonds k, InPatch (p e.1) (4*m) (fun x => (d x e:ℝ)))
    (i : Site k) (l r : ℕ) (hr : m*(2*l+4) ≤ r) :
    InPatch (p i) r (fun x => Rl (d x) i l) := by
  intro x y c hx
  apply Rl_local
  intro e he
  obtain ⟨hb,hi,_⟩ := in_edges.mp he
  have hd := patch_dist hs ((around_iff _ _ _).mp hi)
  have hdist : shellIdx (p i) (p e.1) + 4*m ≤ r := by
    rw [mul_add,mul_comm m 4] at hr
    exact (Nat.add_le_add_right hd _).trans hr
  exact Int.cast_injective (α:=ℝ) ((hl _ ((mem_bonds _).mpr hb)).erode hdist x y c hx)

lemma patch_increment (hs : ∀ e ∈ bonds k,shellIdx (p e.1) (p e.2) ≤ m)
    (hl : ∀ e ∈ bonds k, InPatch (p e.1) (4*m) (fun x => (d x e:ℝ)))
    (i : Site k) (l : ℕ) (v : ℝ) :
    InPatch (p i) (m*(2*l+6)) (fun x => v * increment (d x) i l) := by
  intro x y c hx
  simp only [increment,patch_lift hs hl i (l+1) _ (Nat.mul_le_mul_left m (by omega)) x y c hx,
      patch_lift hs hl i l _ (Nat.mul_le_mul_left m (by omega)) x y c hx]

end Debye.Lift
