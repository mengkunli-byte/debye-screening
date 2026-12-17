import DBHatCost
import DBSquare
import DBGreenBase
/-! # Tensor-product interpolation with the Dirichlet and free wall energies -/
open MeasureTheory Finset Set
open scoped ContDiff
noncomputable section
namespace Debye.Hat
open Grid Energy

structure Frame (q : Square) (n : ℕ) (b : Wall) (L l : ℝ) where
  S : Line n b L l
  T : Line n b L l
  hSA : S.A = q.center.1 - q.radius
  hTA : T.A = q.center.2 - q.radius
  hSB : S.B = q.center.1 + q.radius
  hTB : T.B = q.center.2 + q.radius

variable {L l : ℝ} {n : ℕ} {b : Wall} {q : Square}

lemma Line.band {S : Line n b L l} {i : Fin n} {x : ℝ} (h : S.hat i x ≠ 0) :
    x ∈ Icc (S.A-2*l) (S.B+2*l) := by
  have h₁ := S.close h
  have h₂ : (i.val:ℝ) ≤ n := by exact_mod_cast i.isLt.le
  have h₃ : 0 ≤ extra b := by unfold extra; split <;> norm_num
  exact ⟨by linarith [(abs_le.mp h₁).1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) S.hl.le],
    by linarith [(abs_le.mp h₁).2,S.width,mul_le_mul_of_nonneg_right h₂ S.hl.le,
      mul_nonneg h₃ S.hl.le]⟩

namespace Frame
variable (G : Frame q n b L l)

def piece (i : Site n) (z : Plane) := G.S.hat i.1 z.1 * G.T.hat i.2 z.2

lemma cont_piece (i : Site n) : ContDiff ℝ ∞ (G.piece i) :=
  ((G.S.smooth i.1).comp contDiff_fst).mul ((G.T.smooth i.2).comp contDiff_snd)

lemma piece_nonneg (i : Site n) (z : Plane) : 0 ≤ G.piece i z :=
  mul_nonneg (G.S.nonneg _ _) (G.T.nonneg _ _)

lemma mass (i : Site n) : (∫ z in q.inside, G.piece i z) = l^2 := by
  change (∫ z, G.piece i z ∂area q) = _
  unfold piece
  rw [region_prod,integral_prod_mul (G.S.hat i.1) (G.T.hat i.2)]
  simpa only [line,interval,G.hSA,G.hTA,G.hSB,G.hTB,sq] using congrArg₂ (· * ·)
    (G.S.mass i.1) (G.T.mass i.2)

def value (u : Heights n) (z : Plane) := ∑ i, G.piece i z * u i

lemma smooth (u : Heights n) : ContDiff ℝ ∞ (G.value u) :=
  ContDiff.sum (f:=fun i z => G.piece i z * u i) fun i _ => (G.cont_piece i).mul contDiff_const

lemma active {u : Heights n} {z : Plane} (h : G.value u z ≠ 0) :
    ∃ i : Site n, G.S.hat i.1 z.1 ≠ 0 ∧ G.T.hat i.2 z.2 ≠ 0 := by
  by_contra! hu
  exact h (sum_eq_zero fun i _ => by
    by_cases hf : G.S.hat i.1 z.1 = 0
    · simp [piece,hf]
    · simp [piece,hu i hf])

lemma compact (u : Heights n) : HasCompactSupport (G.value u) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
    (K:=Icc (G.S.A-2*l) (G.S.B+2*l) ×ˢ Icc (G.T.A-2*l) (G.T.B+2*l))
  intro z hz
  obtain ⟨i,h₁,h₂⟩ := G.active hz
  exact ⟨G.S.band h₁,G.T.band h₂⟩

def trial (u : Heights n) : Test := ⟨G.value u,G.smooth u,G.compact u⟩

lemma valid (u : Heights n) : allowed b q (G.trial u) := by
  intro hb
  rw [rectangle]
  let D (S : Line n b L l) := Icc (S.A+S.R.gap*l) (S.B-S.R.gap*l)
  have hd (S : Line n b L l) : D S ⊆ Ioo S.A S.B := by
    intro x hx
    exact ⟨by linarith [hx.1,mul_pos S.R.pos S.hl],by linarith [hx.2,mul_pos S.R.pos S.hl]⟩
  suffices h : tsupport (G.trial u).1 ⊆ D G.S ×ˢ D G.T by
    have h' := h.trans (prod_mono (hd G.S) (hd G.T))
    simpa only [interval,G.hSA,G.hTA,G.hSB,G.hTB] using h'
  refine closure_minimal ?_ (isClosed_Icc.prod isClosed_Icc)
  intro z hz
  obtain ⟨i,h₁,h₂⟩ := G.active (u:=u) hz
  exact ⟨G.S.support_inner hb h₁,G.T.support_inner hb h₂⟩

lemma x_coord (u : Heights n) (x y : ℝ) :
    G.value u (x,y) = G.T.lift (fun j => G.S.lift (fun i => u (i,j)) x) y := by
  simp only [value,Fintype.sum_prod_type_right,piece,Line.lift,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma y_coord (u : Heights n) (x y : ℝ) :
    G.value u (x,y) = G.S.lift (fun i => G.T.lift (fun j => u (i,j)) y) x := by
  simp only [value,Fintype.sum_prod_type,piece,Line.lift,mul_sum,mul_assoc]

lemma x_deriv (u : Heights n) (x y : ℝ) :
    ((G.trial u).dir Test.e₁).1 (x,y) =
      G.T.lift (fun j => deriv (G.S.lift (fun i => u (i,j))) x) y := by
  have h : HasDerivAt (fun s => G.value u (s,y)) (((G.trial u).dir Test.e₁).1 (x,y)) x := by
    have hh := ((G.trial u).diff (x,y)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
    exact hh
  simp only [G.x_coord] at h
  refine h.unique (HasDerivAt.fun_sum
    (A:=fun j s => G.T.hat j y * G.S.lift (fun i => u (i,j)) s)
    (A':=fun j => G.T.hat j y * deriv (G.S.lift (fun i => u (i,j))) x)
    (u:=univ) fun j _ => ?_)
  exact (((G.S.smooth_lift _).differentiable (by simp) x).hasDerivAt.const_mul (G.T.hat j y))

lemma y_deriv (u : Heights n) (x y : ℝ) :
    ((G.trial u).dir Test.e₂).1 (x,y) =
      G.S.lift (fun i => deriv (G.T.lift (fun j => u (i,j))) y) x := by
  have h : HasDerivAt (fun s => G.value u (x,s)) (((G.trial u).dir Test.e₂).1 (x,y)) y := by
    have hh := ((G.trial u).diff (x,y)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
    exact hh
  simp only [G.y_coord] at h
  refine h.unique (HasDerivAt.fun_sum
    (A:=fun i s => G.S.hat i x * G.T.lift (fun j => u (i,j)) s)
    (A':=fun i => G.S.hat i x * deriv (G.T.lift (fun j => u (i,j))) y)
    (u:=univ) fun i _ => ?_)
  exact (((G.T.smooth_lift _).differentiable (by simp) y).hasDerivAt.const_mul (G.S.hat i x))

private lemma axis (S T : Line n b L l) (u : Fin n → Fin n → ℝ)
    (g : ℝ → ℝ → ℝ)
    (hi : IntegrableOn (fun x => ∫ y in Ioo T.A T.B, g x y) (Ioo S.A S.B))
    (h : ∀ x y, g x y = (T.lift (fun j => deriv (S.lift (u j)) x) y)^2) :
    (∫ x in Ioo S.A S.B, ∫ y in Ioo T.A T.B, g x y) ≤
      L * ∑ j, cost b (u j) := by
  have hg (j : Fin n) : IntegrableOn (fun x => (deriv (S.lift (u j)) x)^2) (Ioo S.A S.B) :=
    (((S.smooth_lift (u j)).continuous_deriv (by simp)).pow 2).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hc := (integrable_finsetSum univ (fun i _ => hg i)).const_mul l
  apply le_trans (integral_mono hi hc (fun x => by simp only [h]; exact T.contraction _))
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hg i),mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  have hh := mul_le_mul_of_nonneg_left (S.grad_bound (u i)) S.hl.le
  rwa [← mul_assoc,mul_div_cancel₀ _ S.hl.ne'] at hh

lemma energy_bound (u : Heights n) {d : ℝ} (hd : 0 < d) (hb : b ≠ .P) :
    energy d (energyRegion b q) (G.trial u) ≤ L * (box n d 0 0 b).q u := by
  have hk : 0 ≤ stiffness d := by unfold stiffness; positivity
  have hu (v : Plane) : Integrable (fun z => (((G.trial u).dir v).1 z)^2) (area q) :=
    (test_lp q.inside ((G.trial u).dir v)).integrable_sq
  rw [energyRegion,ite_eq_right hb,energy,price_split,mul_left_comm L]
  apply mul_le_mul_of_nonneg_left _ hk
  change (∫ z, (((G.trial u).dir Test.e₁).1 z)^2 + (((G.trial u).dir Test.e₂).1 z)^2
    ∂area q) ≤ _
  rw [integral_add (hu _) (hu _),mul_add,region_prod]
  have hx := hu Test.e₁
  have hy := hu Test.e₂
  change Integrable _ (area q) at hx hy
  rw [region_prod] at hx hy
  rw [integral_prod _ hx,integral_prod_symm _ hy]
  apply add_le_add
  · have he := axis G.S G.T (fun j i => u (i,j))
      (fun x y => (((G.trial u).dir Test.e₁).1 (x,y))^2)
    simp only [G.hSA,G.hSB,G.hTA,G.hTB] at he
    exact he hx.integral_prod_left (fun x y => congrArg (· ^ 2) (G.x_deriv u x y))
  · have he := axis G.T G.S (fun i j => u (i,j))
      (fun y x => (((G.trial u).dir Test.e₂).1 (x,y))^2)
    simp only [G.hSA,G.hSB,G.hTA,G.hTB] at he
    exact he hy.integral_prod_right (fun y x => congrArg (· ^ 2) (G.y_deriv u x y))

lemma inside_int {f : Plane → ℝ} (hf : Continuous f) : IntegrableOn f q.inside := by
  rw [rectangle]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

lemma total (u : Heights n) : (∫ z in q.inside, (G.trial u).1 z) = l^2 * ∑ i,u i := by
  have hh i := (inside_int (q:=q) (G.cont_piece i).continuous).integrable.mul_const (u i)
  change (∫ z in q.inside, ∑ i, G.piece i z * u i) = _
  simp only [integral_finsetSum _ (fun i _ => hh i),integral_mul_const,G.mass,mul_sum]

lemma centered_int [NeZero n] (u : Heights n) :
    centerProbe b q (G.trial (centerAt b u)) = G.value (centerAt b u) := by
  by_cases h : b = .D
  · simp only [centerProbe,h,ite_true]; rfl
  have hp : (Fintype.card (Site n) : ℝ) ≠ 0 := by positivity
  have hu : (∑ i, centerAt b u i) = 0 := by
    simp only [centerAt,ite_eq_right h,centered,averageH,sum_sub_distrib,sum_const,
      card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hp,sub_self]
  simp only [centerProbe,ite_eq_right h,average,integral_smul_measure,G.total,hu,mul_zero,smul_zero,sub_zero]
  rfl

end Frame
end Debye.Hat
