import DBLogHatBase
/-! Uniformly bounded C∞ interpolants with optimally normalized
Dirichlet energy. The mesh is fixed: only the slope slack is removed. -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.Hat.Log
open Grid
variable {n : ℕ} {L : ℝ}

def price (m : ℕ) : ℝ := 1 + 1/((m:ℝ)+1)
def ramp (m : ℕ) : Ramp (price m) :=
  (build (show 1 < price m from lt_add_of_pos_right _ (by positivity))).some

lemma limit : Tendsto price atTop (𝓝 1) := by
  unfold price
  simpa only [add_zero] using
    tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1:ℝ)

lemma deficit (R : Ramp L) : Monotone (fun x => L*x-R.f x) := by
  apply monotone_of_deriv_nonneg
  · exact (differentiable_const _).mul differentiable_id |>.sub R.diff
  intro x
  have hh := (((hasDerivAt_id' x).const_mul L).sub (R.diff x).hasDerivAt).deriv
  simp only [mul_one] at hh
  exact hh.symm ▸ sub_nonneg.mpr (R.slope x).2

def clamp (x : ℝ) := max 0 (min x 1)

lemma through (x : ℝ) :
    Tendsto (fun m => (ramp m).f x) atTop (𝓝 (clamp x)) := by
  rcases le_total x 0 with h | h
  · simp only [clamp,min_eq_left (h.trans zero_le_one),max_eq_left h]
    exact tendsto_const_nhds.congr (fun m => ((ramp m).left x (h.trans (ramp m).pos.le)).symm)
  rcases le_total 1 x with h'|h'
  · simp only [clamp,min_eq_right h',max_eq_right zero_le_one]
    exact tendsto_const_nhds.congr (fun m => ((ramp m).right x
      ((sub_le_self _ (ramp m).pos.le).trans h')).symm)
  simp only [clamp,min_eq_left h',max_eq_right h]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun m => 1-price m*(1-x)) atTop (𝓝 x) by
      simpa using (limit.mul_const (1-x)).const_sub (1:ℝ))
    (show Tendsto (fun m => price m*x) atTop (𝓝 x) by simpa using limit.mul_const x)
  · intro m
    have hw := deficit (ramp m) h'
    dsimp only at hw ⊢
    rw [(ramp m).right 1 (sub_le_self _ (ramp m).pos.le)] at hw
    linarith
  intro m
  have hw := deficit (ramp m) h
  dsimp only at hw ⊢
  rw [(ramp m).left 0 (ramp m).pos.le] at hw
  linarith

lemma tri_eq (x : ℝ) : clamp (x+1) - clamp x = tri x := by
  unfold clamp tri
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h,min_eq_left (by linarith),min_eq_left (by linarith),
      max_eq_left h,sub_zero,sub_neg_eq_add,add_comm x 1]
  rw [abs_of_nonneg h,min_eq_right (by linarith),max_eq_right zero_le_one,
    max_eq_right (le_min h zero_le_one)]
  rcases le_total x 1 with h'|h'
  · rw [min_eq_left h',max_eq_right (by linarith)]
  rw [min_eq_right h',sub_self,max_eq_left (by linarith)]

def line (n : ℕ) (R : Ramp L) : Line n .D L 1 where
  R := R
  hl := zero_lt_one
  A := -1
  B := n
  hab := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  width := by simp [extra]
  c i := i.val - (1:ℝ)
  space i j h := by
    have ht : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
    linarith
  middle i _ := by
    simp only [ite_true,sub_zero,mul_one]
    have ht : (i.val:ℝ) ≤ n := by exact_mod_cast (show i.val ≤ n by omega)
    exact ⟨by linarith [Nat.cast_nonneg (α:=ℝ) i.val],by linarith,by ring⟩
  first h := (h rfl).elim
  last h := (h rfl).elim
  range i := by constructor <;> linarith

def square (n : ℕ) : Square :=
  ⟨(((n:ℝ)-1)/2,((n:ℝ)-1)/2),((n:ℝ)+1)/2,by positivity⟩

def frame (n : ℕ) (R : Ramp L) : Frame (square n) n .D L 1 where
  S := line n R
  T := line n R
  hSA := by simp only [line,square];ring
  hSB := by simp only [line,square];ring
  hTA := by simp only [line,square];ring
  hTB := by simp only [line,square];ring

lemma hat_limit (i : Fin n) (x : ℝ) :
    Tendsto (fun m => (line n (ramp m)).hat i x) atTop (𝓝 (tri (x - i.val))) := by
  rw [←tri_eq]
  simpa [line,Line.hat,Line.front,sub_sub_eq_add_sub,add_sub_assoc,add_comm,add_left_comm,show x+(1-i.val)=x-i.val+1 by ring]
    using (through (x-i.val+1)).sub (through (x-i.val))

lemma hat_le (R : Ramp L) (i : Fin n) (x : ℝ) : (line n R).hat i x ≤ 1 :=
  (sub_le_self _ (R.nonneg _)).trans (R.le_one _)

lemma energy_bound (f : Heights n) (hf : ∀ i,0 < groundedEnds i → f i = 0)
    (R : Ramp L) :
    let u := (frame n R).trial f
    Radial.pair u.1 u.1 ≤ L * Shell.grad f := by
  let u := (frame n R).trial f
  have hs : tsupport u.1 ⊆ (square n).inside := (frame n R).valid f rfl
  have he : stiffness 1 * Radial.pair u.1 u.1 =
      energy 1 (energyRegion .D (square n)) u := by
    unfold Radial.pair energy
    rw [energyRegion,ite_eq_right (by decide),setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simp only [Radial.dot,sq]
    intro y hy
    simp [fderiv_of_notMem_tsupport ℝ (mt (@hs y) hy)]
  have ht : (box n 1 0 0 .D).q f = stiffness 1 * Shell.grad f := by
    have hz : ∀ i, ((box n 1 0 0 .D).mass i)*(f i)^2=0 := by
      intro i
      rcases (Nat.zero_le (groundedEnds i)).eq_or_lt with h|h
      · simp [box,←h]
      simp [hf i h]
    simp only [RealBox.q,hz,sum_const_zero,zero_add]
    simp only [box,Shell.grad,Shell.diffCost,mul_sum]
  apply le_of_mul_le_mul_left _ (show 0 < stiffness 1 by unfold stiffness;positivity)
  rw [he,mul_left_comm,←ht]
  exact (frame n R).energy_bound f zero_lt_one (by decide)

theorem smooth : SmoothInterpolation := by
  intro n f hf
  refine ⟨fun m => (frame n (ramp m)).trial f,price,∑i,|f i|,limit,
    fun m => energy_bound f hf (ramp m),?_,?_⟩
  · intro m x
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg ((frame n (ramp m)).piece_nonneg i x)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left
      ((line n (ramp m)).nonneg i.2 x.2) (hat_le (ramp m) i.1 x.1)).trans (hat_le (ramp m) i.2 x.2))
  intro x
  exact tendsto_finsetSum univ (fun i _ =>
    ((hat_limit i.1 x.1).mul (hat_limit i.2 x.2)).mul_const (f i))
end Debye.Hat.Log
