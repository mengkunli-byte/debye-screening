import DBLogAnnulus

/-! Local shifts of the variational supremum. A change of one circle
in a disjoint pair only changes the self-energy at that circle. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.Radial

variable {x y : Plane} {a b r d : ℝ} {q : Square} {w : Wall}
  {A B : Test → ℝ} {m M s t : ℝ}

def variational (w : Wall) (q : Square) (d : ℝ) (A : Test → ℝ) :=
  {v : ℝ | ∃ u : Test, allowed w q u ∧ v = 2*A u - energy d (energyRegion w q) u}

def AffineProbe (A : Test → ℝ) : Prop :=
  ∀ (v u : Test) (t : ℝ), A (transTest v u t) = A v + t * A u

lemma energy_support (w : Wall) (q : Square) : q.inside ⊆ energyRegion w q := by
  unfold energyRegion
  split
  · exact subset_univ _
  · exact Subset.rfl

lemma shift_ub (hd : 0 < d) (ha : 0 < a) (hab : a < b) (hx : x ∈ q.core b)
    (hA : AffineProbe A) (hs : IsLUB (variational w q d A) s)
    (ht : IsLUB (variational w q d B) t)
    (hAB : ∀ v, A v - B v = m * (mean x a v.1 - mean x b v.1))
    (hM : Tendsto (fun n => A (ann x ha b n)) atTop (𝓝 M)) :
    t ≤ s - 2*d*m*(2*M - m*(Real.log b - Real.log a)) := by
  apply ht.2
  rintro _ ⟨v,hv,rfl⟩
  let c := 2*d*m
  let K := stiffness d
  let P := ann x ha b
  let E := energy d (energyRegion w q) v
  have h1 := ((hM.const_mul c).const_add (A v)).const_mul 2
  have h2 := ((((ann_weak x ha hab v).const_mul (2*c)).add
    ((ann_self x ha hab).const_mul (c^2))).const_mul K).const_add E
  have hbound := le_of_tendsto' (h1.sub h2) (b:=s) (fun n => by
    have hu := ann_support ha hx n
    have hh := hs.1 (show 2 * A (transTest v (P n) c) -
        energy d (energyRegion w q) (transTest v (P n) c) ∈ _ from
        ⟨_,trans_allowed hv hu c,rfl⟩)
    rw [hA v (P n) c,trans_energy v (P n) _ (hu.trans (energy_support _ _))] at hh
    exact hh)
  dsimp only [K,E,c,stiffness] at hbound
  rw [show A v = B v + m*(mean x a v.1 - mean x b v.1) by linarith [hAB v]] at hbound
  rw [le_sub_iff_add_le]
  convert hbound using 1
  field_simp
  ring

theorem shift_lub (hd : 0 < d) (ha : 0 < a) (hab : a < b) (hx : x ∈ q.core b)
    (hA : AffineProbe A) (hB : AffineProbe B) (hs : IsLUB (variational w q d A) s)
    (ht : IsLUB (variational w q d B) t)
    (hAB : ∀ v, A v - B v = m * (mean x a v.1 - mean x b v.1))
    (hM : Tendsto (fun n => B (ann x ha b n)) atTop (𝓝 M)) :
    s = t + 2*d*m*(2*M + m*(Real.log b - Real.log a)) := by
  have hl : Tendsto (fun n => A (ann x ha b n)) atTop
      (𝓝 (M + m*(Real.log b - Real.log a))) := by
    refine (hM.add ((ann_in x ha hab).const_mul m)).congr fun n => ?_
    have h := hAB (ann x ha b n)
    rw [ann_at x ha (ha.trans hab),sub_zero] at h
    linarith only [h]
  have h1 := shift_ub hd ha hab hx hA hs ht hAB hl
  have h2 := shift_ub hd ha hab hx hB ht hs (m:=-m) (fun v => by linarith [hAB v]) hM
  linarith only [h1,h2]

def contrast (x y : Plane) (a r : ℝ) (v : Test) : ℝ :=
  mean x a v.1 - mean y r v.1

lemma affine_contrast (x y : Plane) (ha : 0 < a) (hr : 0 < r) :
    AffineProbe (contrast x y a r) := by
  intro v u t
  unfold contrast
  rw [trans_mean v u t x ha,trans_mean v u t y hr]
  ring

lemma contrast_lub (hd : 0 < d) (ha : 0 < a) (hab : a < b)
    (hr : 0 < r) (hx : x ∈ q.core b) (hy : b + r ≤ sep x y)
    (hs : IsLUB (variational w q d (contrast x y a r)) s)
    (ht : IsLUB (variational w q d (contrast x y b r)) t) :
    s = t + 2*d*(Real.log b - Real.log a) := by
  have hb := ha.trans hab
  have h := shift_lub hd ha hab hx (affine_contrast x y ha hr) (affine_contrast x y hb hr)
    hs ht (m:=1) (M:=0) (fun v => by simp [contrast]) (by
      simpa only [contrast,ann_out ha hr hy,ann_at x ha hb,sub_zero] using
        (tendsto_const_nhds (f:=atTop (α:=ℕ)) (x:=(0:ℝ))))
  simpa only [mul_one,mul_zero,zero_add,one_mul] using h

end Debye.Radial
