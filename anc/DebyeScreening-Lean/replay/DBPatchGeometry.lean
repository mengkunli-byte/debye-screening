import DBMeshGuard

/-! A single mesh-independent exponent for arbitrary fixed windows.
Near the physical boundary no estimate of this form is asserted. -/

noncomputable section
open Filter MeasureTheory
namespace Debye.Cross
open Grid

variable {s n N H : ℕ} {q r Q : Square} {R D C T p β z bK : ℝ}

def cutoff (s : ℕ) (R : ℝ) := 16*(s:ℝ)+8*(R+4)
def scaleD (s : ℕ) (D : ℝ) := D/(4*s)
def exponent (s : ℕ) := 1/(8*(s:ℝ))

lemma exponent_pos (hs : 0 < s) : 0 < exponent s := by unfold exponent; positivity

lemma exponent_mul (s : ℕ) (D : ℝ) : -2*exponent s*D = -(scaleD s D) := by
  unfold exponent scaleD
  ring

lemma scale_mul (hs : 0 < s) (D : ℝ) : (scaleD s D+1)*s = D/4+s := by
  unfold scaleD
  field_simp

lemma center_mem (q : Square) : q.center ∈ q.closed := by
  simp [Square.closed,q.pos.le]

theorem Fit.surround (h : Fit s n Q) (hN : 0 < N) (hq : q.radius = R)
    (hr : r.radius = R) (he : Separated q r D) (hd : cutoff s R ≤ D)
    (hQ : ‖q.center‖ + (R+4) + (D/4+s+1) + 45*s ≤ Q.clearance)
    (hH : 2*(R+4) ≤ (H:ℝ)) {a b : Site (order Q N) → ℝ}
    (ha : Near Q q N a) (hb : Near Q r N b) :
    Surround (origin (s*N)) (s*N) n H (scaleD s D) a b := by
  let y := fun i : Site (order Q N) => location Q.center (mesh N) i
  have hs : (1:ℝ) ≤ s := by exact_mod_cast h.scale
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hR : 0 < R := hq ▸ q.pos
  unfold cutoff at hd
  refine ⟨Nat.mul_pos h.scale hN,(le_div_iff₀ (by linarith : (0:ℝ)<4*s)).mpr
    (by linarith),?_,?_,?_⟩
  · intro i j hi hj
    rw [lattice_dist hN Q.center,Nat.cast_mul,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hn.le
    have hu : (H:ℝ) ≤ H*(s:ℝ) := le_mul_of_one_le_right (by positivity) hs
    apply (norm_sub_le_norm_sub_add_norm_sub (y i) q.center (y j)).trans
    rw [norm_sub_rev q.center (y j)]
    unfold y
    linarith [ha i hi,ha j hj]
  · intro i j hi hj
    rw [lattice_dist hN Q.center,Nat.cast_mul,←mul_assoc,scale_mul h.scale]
    apply mul_le_mul_of_nonneg_right _ hn.le
    have h₀ := (he _ (center_mem q) _ (center_mem r)).trans (sep_upper q.center r.center)
    have h₁ := norm_sub_le_norm_sub_add_norm_sub q.center (y i) r.center
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (y i) (y j) r.center
    rw [norm_sub_rev q.center (y i)] at h₁
    unfold y at h₁ h₂
    linarith [ha i hi,hb j hj]
  · intro i j hi hd'
    rw [lattice_dist hN Q.center,Nat.cast_mul,←mul_assoc,scale_mul h.scale] at hd'
    have hu : ‖y i-y j‖ ≤ D/4+s+1 := by
      apply (mul_le_mul_iff_left₀ hn).mp
      unfold y
      have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
      linarith
    apply h.inside hN
    have hi' := norm_sub_le_norm_sub_add_norm_sub (y j) (y i) q.center
    rw [norm_sub_rev (y j) (y i)] at hi'
    have hn' := norm_le_norm_sub_add (y j) q.center
    unfold y at hi' hn' hu
    linarith only [hn',hi',hu,ha i hi,hq,hQ]

/-- This input involves the unmarked field only. -/
def MeshControl (β z bK : ℝ) (s : ℕ) (T p : ℝ) : Prop :=
  ∀ᶠ Q in Square.exhaust, ∀ᶠ N in (atTop : Filter ℕ),
    Control (stage β z bK Q N) (origin (s*N)) (s*N) (depth s Q)
      (gridTiles (order Q N) (origin (s*N)) (s*N)) ((s*N)^2) T p

lemma rough (B : RealBox (Grid.Site n)) (h : B.Grounded) (a b : Grid.Site n → ℝ) :
    B.probConnect a b ≤ 1 := by
  have := B.prob h
  rw [← B.marked_connection _ _ h]
  have := B.marked_prob h
  exact (measureReal_mono (Set.subset_univ _) (measure_ne_top B.marked _)).trans
    (by simp)

end Debye.Cross
