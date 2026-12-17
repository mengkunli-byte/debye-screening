import DBWindGrid
import DBBulk
import DBPinFence
import DBBlockPoincare

/-! A deterministic capacity estimate on the actual free square,
with a constant independent of its cutoff size. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Cross
open Grid Pins Pins.Reindex
variable {m n R N d : ℕ} {β A r K : ℝ} {C : RealBox (Site d)}
    {T H O V J : Finset (Site m)} {f : Heights d → ℝ} {x : Cell}

open Shell

def pad (R : ℕ) := heart (side R) false 1 (inner R) (4*R+1)
def ringFence (R t : ℕ) := fence (side R) false 1 (inner R) t
def chamber (R t : ℕ) := heart (side R) false 1 (inner R) t

lemma local_rad (i : Site (side R)) :
    meshRad false 1 (inner R) i =
      max (Nat.dist i.1.val (24*R)) (Nat.dist i.2.val (24*R)) := by
  simp [meshRad,inner,rotate,lattice]

lemma in_pad (R : ℕ) : centerPin R ∈ pad R := by
  simp [pad,heart,local_rad,centerPin]

variable {o h : ℕ}
lemma pad_inside (hh : 4*R < o) : pad R ⊆ chamber R o :=
  fun _ he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.trans_le hh⟩

lemma ringFence_ne (ho : o ≤ 16*R) : (ringFence R o).Nonempty := by
  let i : Site (side R) := (⟨24*R+o,by unfold side; omega⟩, (centerPin R).2)
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,by
    rw [local_rad]; simp only [i,centerPin,Nat.dist];omega⟩⟩

lemma chamber_screen (β A : ℝ) (hh : 4*R < h) (ho : h < o) :
    Screen (box (side R) β A 0 .N) (pad R) (ringFence R h) (ringFence R o) (chamber R h) := by
  refine ⟨pad_inside hh,?_,?_,heart_cut (Subset.refl _) _ _ _ _⟩
  · intro i hi
    exact mem_compl.mpr fun hf => ((mem_filter.mp hi).2.trans ho).ne (mem_filter.mp hf).2
  exact disjoint_left.mpr fun _ hi hj =>
    ho.ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

lemma pad_capacity (hR : 0 < R) (ho : 4*R < o) (ho' : o ≤ 16*R)
    (x : Heights (side R)) (u : ℝ) (hu : ∀ i∈pad R,x i=u)
    (hz : ∀ i∈ringFence R o,x i = 0) : u^2 ≤ 49 * grad x := by
  let w : Fin R → Fin (side R) := fun j => ⟨24*R+j.val,by unfold side;omega⟩
  let a : Fin (side R) := ⟨24*R,by unfold side;omega⟩
  let b : Fin (side R) := ⟨24*R+o,by unfold side;omega⟩
  have hrow (j : Fin R) (_ : j∈univ) :
      u^2 ≤ (side R:ℝ) * budget x Prod.snd (w j) := by
    have hk := row_grad x (w j) a b
    have hp : (a,w j) ∈ pad R :=
      mem_filter.mpr ⟨mem_univ _,by rw [local_rad];simp only [a,w,Nat.dist];omega⟩
    have hq : (b,w j) ∈ ringFence R o :=
      mem_filter.mpr ⟨mem_univ _,by rw [local_rad];simp only [b,w,Nat.dist];omega⟩
    rwa [hu _ hp,hz _ hq,sub_zero] at hk
  have hinj : Function.Injective w := by
    intro i j he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  have h₀ := sum_le_sum hrow
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,← sum_image hinj.injOn] at h₀
  have h₁ : (∑ i ∈ univ.image w,budget x Prod.snd i) ≤ grad x := by
    rw [←budget_sum x Prod.snd]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    exact fun i _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h₂ : (side R : ℝ) ≤ R * 49 := by exact_mod_cast (show side R ≤ R * 49 by unfold side;omega)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < R by positivity)
  rw [←mul_assoc]
  exact h₀.trans ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans
    (mul_le_mul_of_nonneg_right h₂ (grad_nonneg x)))

end Debye.Cross
