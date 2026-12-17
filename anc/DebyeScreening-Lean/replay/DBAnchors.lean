import DBPinSum

/-!
# Existence of two contours and b+b anchors with bounded joint cost

The only field-specific inputs are the pointwise mixed insertion estimate,
nonnegative pair kernels, and their total mass under the laws with just the
earlier auxiliary pins. In particular we do not assume a uniform bound on
a two-point kernel near any pinned segment.
-/

noncomputable section
open Finset
namespace Debye.Pins

variable {Ω : Type*} [Fintype Ω]
def Av (f g : Ω → ℝ) := ∑ ω, f ω ≤ ∑ ω, g ω

lemma Av.trans {f g h : Ω → ℝ} (hf : Av f g) (hg : Av g h) : Av f h :=
  le_trans hf hg

lemma Av.point {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : Av f g :=
  sum_le_sum fun ω _ => h ω

lemma Av.shift {f g : Ω → ℝ} (c : ℝ) (h : Av f g) :
    Av (fun ω => c+f ω) (fun ω => c+g ω) := by
  unfold Av
  rw [sum_add_distrib,sum_add_distrib]
  exact add_le_add le_rfl h

lemma Av.sum {I : Type*} (s : Finset I) {f g : I → Ω → ℝ}
    (h : ∀ i ∈ s, Av (f i) (g i)) :
    Av (fun ω => ∑ i ∈ s, f i ω) (fun ω => ∑ i ∈ s, g i ω) := by
  unfold Av
  rw [sum_comm, sum_comm (s:=univ) (t:=s)]
  exact sum_le_sum h

lemma Av.exists [Nonempty Ω] {f g : Ω → ℝ} (h : Av f g) :
    ∃ ω, f ω ≤ g ω := by
  obtain ⟨ω,_,hω⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨ω,hω⟩

variable {b n m : ℕ} {A R C : ℝ}
    {β γ X Y : Type*} [Fintype β] [Fintype γ]
    (U : Plan n β X b A R) (V : Plan m γ Y b A R)

abbrev Couple (n m : ℕ) (β γ : Type*) := Sample n β × Sample m γ

def Seen {i j : ℕ} (f : Couple n m β γ → ℝ) (ω ξ : Couple n m β γ) :=
  Past i ω.1 ξ.1 → Past j ω.2 ξ.2 → f ω = f ξ

theorem two_charge (hA : 0 ≤ A) (hR : 0 ≤ R)
    {i j : ℕ} (hi : i ≤ b) (hj : j ≤ b) (x : X) (y : Y)
    (f : Couple n m β γ → ℝ) (hf : ∀ ω, 0 ≤ f ω)
    (hp : ∀ ω ξ, Seen (i:=i) (j:=j) f ω ξ) :
    Av (fun ω => U.patch i ω.1 x * (V.patch j ω.2 y * f ω))
      (fun ω => (price A R b i * price A R b j) * f ω) := by
  unfold Av
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (α₁:=Sample n β) (α₂:=Sample m γ)]
  dsimp only
  calc
    _ ≤ ∑ ω : Sample n β, ∑ ξ : Sample m γ,
        U.patch i ω x * (price A R b j * f (ω,ξ)) := by
      apply sum_le_sum
      intro ω _
      rw [← mul_sum,← mul_sum,← mul_sum]
      exact mul_le_mul_of_nonneg_left (V.charge hj y (fun ξ => f (ω,ξ))
        (fun _ => hf _) (fun _ _ hh => hp _ _ (fun _ _ => rfl) hh)) (U.patch_nonneg i ω x)
    _ ≤ _ := by
      rw [sum_comm,sum_comm (s:=univ (α:=Sample n β)) (t:=univ (α:=Sample m γ))]
      apply sum_le_sum
      intro ξ _
      have ht := U.charge hi x (fun ω => price A R b j * f (ω,ξ))
        (fun _ => mul_nonneg (price_nonneg hA hR b j) (hf _))
        (fun _ _ hh => congrArg (price A R b j * ·) (hp _ _ hh (fun _ _ => rfl)))
      simp_rw [mul_assoc (price A R b i),← mul_sum]
      simp_rw [← mul_sum] at ht
      exact ht

variable [Fintype X] [Fintype Y]

def paired (i j : ℕ) (F : X → Y → ℝ) (ω : Couple n m β γ) :=
  ∑ x, ∑ y, U.patch i ω.1 x * (V.patch j ω.2 y * F x y)

theorem weighted_charge (hA : 0 ≤ A) (hR : 0 < R)
    {i j : ℕ} (hi : i ≤ b) (hj : j ≤ b)
    (F : Couple n m β γ → X → Y → ℝ) (hf : ∀ ω x y, 0 ≤ F ω x y)
    (hp : ∀ x y ω ξ, Seen (i:=i) (j:=j) (fun w => F w x y) ω ξ)
    (ht : ∀ ω, (∑ x, ∑ y, F ω x y) ≤ total C R i j) :
    Av (fun ω => paired U V i j (F ω) ω)
      (fun _ => price A R b i * price A R b j * total C R i j) := by
  refine Av.trans
    (Av.sum univ fun x _ => Av.sum univ fun y _ =>
       two_charge U V hA hR.le hi hj x y (fun ω => F ω x y)
          (fun _ => hf _ x y) (hp x y)) (Av.point ?_)
  intro ω
  simp_rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (ht ω)
    (mul_nonneg (price_nonneg hA hR.le b i) (price_nonneg hA hR.le b j))

def logCost (Z : ℕ → ℕ → ℝ) (b : ℕ) :=
  Real.log (Z (b+1) (b+1)) - Real.log (Z 0 (b+1)) -
     (Real.log (Z (b+1) 0) - Real.log (Z 0 0))

/-- n,m are the sizes of separated deterministic nets in the two annuli;
β,γ enumerate the possible radii. Z uses indices 0,…,b+1. -/
theorem anchors [Nonempty β] [Nonempty γ] (hA : 0 ≤ A) (hR : 0 < R)
    (hC : 0 ≤ C) (hb : (b:ℝ) ≤ R) (hb' : R ≤ ((b:ℝ)+1)^2)
    (Z : Couple n m β γ → ℕ → ℕ → ℝ)
    (F : ℕ → ℕ → Couple n m β γ → X → Y → ℝ)
    (hf : ∀ i ≤ b, ∀ j ≤ b, ∀ ω x y, 0 ≤ F i j ω x y)
    (hp : ∀ i ≤ b, ∀ j ≤ b, ∀ x y ω ξ,
      Seen (i:=i) (j:=j) (fun w => F i j w x y) ω ξ)
    (ht : ∀ i ≤ b, ∀ j ≤ b, ∀ ω, (∑ x, ∑ y, F i j ω x y) ≤ total C R i j)
    (hz : ∀ ω i, i ≤ b → ∀ j ≤ b,
      inc (Z ω) i j ≤ first C i j + paired U V i j (F i j ω) ω) :
    ∃ ω, logCost (Z ω) b ≤ C+20*C*A^2 := by
  apply Av.exists (f:=fun ω => logCost (Z ω) b) (g:=fun _ => C+20*C*A^2)
  let G (i j : ℕ) (ω : Couple n m β γ) := first C i j + paired U V i j (F i j ω) ω
  have h0 (i) (hi : i ∈ range (b+1)) (j) (hj : j ∈ range (b+1)) :
      Av (G i j) (fun _ => bill A R C b i j) := by
    have hu : i ≤ b := Nat.le_of_lt_succ (mem_range.mp hi)
    have hv : j ≤ b := Nat.le_of_lt_succ (mem_range.mp hj)
    exact Av.shift _ (weighted_charge U V hA hR hu hv (F i j)
      (hf _ hu _ hv) (hp _ hu _ hv) (ht _ hu _ hv))
  apply Av.trans _ ((Av.sum (range (b+1)) fun i hi => Av.sum (range (b+1)) (h0 i hi)).trans
    (Av.point fun _ => bill_sum hR hC hb hb'))
  apply Av.point
  intro ω
  exact pin_bound (Z ω) (fun i j => G i j ω) (b+1) (b+1)
    (fun i hi j hj => hz ω i (Nat.le_of_lt_succ hi) j (Nat.le_of_lt_succ hj))

end Debye.Pins
