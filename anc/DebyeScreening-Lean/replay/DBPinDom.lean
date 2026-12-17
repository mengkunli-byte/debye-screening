import DBPinExpect

/-!
# §5.1: restoring external bonds is maximized at zero on any marginal

This comparison is for arbitrary cylindrical tests, with constant the
ratio of the two normalized *real* zero-trace densities.
-/
open MeasureTheory Finset
noncomputable section
namespace Debye.Pins
open RealBox

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J S : Finset ι} {A B : RealBox ι}
  {F : (ι → ℝ) → ℝ}

def pure (I : Finset ι) : LatentSpan Empty I →ₗ[ℝ] (ι → ℝ) :=
  (put I).comp (LinearMap.snd ℝ _ _)

omit [Fintype ι] in
lemma pure_inj (I : Finset ι) : Function.Injective (pure I) :=
  fun _ _ h => Prod.ext (Subsingleton.elim _ _) (put_inj I h)

lemma mixed_fibre (B : RealBox ι) (ha : ∀ i,0 ≤ B.activity i)
    (I : Finset ι) (y : ι → ℝ) :
    (B.aligned ha).mass (Aligned.along (pure I)) y 0 (mix Empty I) = fibre B I y := by
  have h : (Measure.count : Measure (Empty → ℤ)).real Set.univ = 1 := by
    rw [Subsingleton.eq_univ_of_nonempty (Set.singleton_nonempty (0 : Empty → ℤ)) |>.symm]
    simp [Measure.real]
  change (∫ z : (Empty → ℤ) × (I → ℝ), (B.aligned ha).weight 0 (y + put I z.2)
    ∂Measure.count.prod volume) = _
  rw [B.aligned_weight ha,integral_fun_snd (fun u => B.weight (y + put I u)),h,one_smul]
  rfl

structure Restore (A B : RealBox ι) : Prop where
  bot : A.Grounded
  top : B.Grounded
  pos : ∀ i,0 ≤ A.activity i
  top_pos : ∀ i,0 ≤ B.activity i
  raises : (A.aligned pos).Raises (B.aligned top_pos)

omit [DecidableEq ι] in
lemma restore_of (ha : A.Grounded) (hb : B.Grounded) (hp : ∀ i,0 ≤ A.activity i)
    (hk : B.K = A.K) (he : B.activity = A.activity)
    (hf : A.bonds ⊆ B.bonds) (hm : ∀ i,A.mass i ≤ B.mass i) :
    Restore A B :=
  have hq : ∀ i, 0 ≤ B.activity i := he.symm ▸ hp
  ⟨ha,hb,hp,hq,restore ha.1.le hp hq hk he hf hm⟩

lemma Restore.dom (h : Restore A B) (I : Finset ι) (y : ι → ℝ) :
    fibre B I y * fibre A I 0 ≤ fibre A I y * fibre B I 0 := by
  simpa only [mixed_fibre] using h.raises.dom (A.proper h.bot h.pos (pure_inj I)) y 0

def rat (B : RealBox ι) (S I : Finset ι) := fibre B (S \ I) 0 / fibre B S 0

lemma rat_all (B : RealBox ι) (I : Finset ι) : rat B univ I = fibre B Iᶜ 0 / B.Z := by
  rw [rat,fibre_all,show univ \ I = Iᶜ from by ext; simp]

lemma marginal (h : B.Grounded) (hp : ∀ i,0 ≤ B.activity i) (J : Finset ι) :
    (∫ v,fibre B Jᶜ (put J v)) = B.Z := by
  have hx := ((admits_all h (Jᶜ ∪ J)).release_zero hp disjoint_compl_left).2
  rw [show Jᶜ ∪ J = univ from by ext i; simp; tauto,fibre_all] at hx
  exact hx

theorem Restore.transfer (h : Restore A B) (hf : TestOn F I) {C : ℝ}
    (hc : rat B univ I ≤ C * rat A univ I) :
    (∫ x,F x ∂B.law) ≤ C * ∫ x,F x ∂A.law := by
  rw [rat_all,rat_all] at hc
  have hm := hf.probe_int h.top h.top_pos
  have hn := hf.probe_int h.bot h.pos
  have hx := marginal h.top h.top_pos I
  have hy := marginal h.bot h.pos I
  have ha (x) := (admits_all h.bot Iᶜ).pos h.pos (put I x)
  have H := kernel_transfer (f:=fun x => fibre B Iᶜ (put I x))
    (g:=fun x => fibre A Iᶜ (put I x)) (H:=fun x => F (put I x))
    (fun x => (ha x).le) (ha 0) (fun _ => hf.lo _)
    (by rw [hx];exact B.Z_pos h.top) (by rw [hy];exact A.Z_pos h.bot)
    (by intro x;rw [map_zero];exact h.dom _ _) (by rw [hx,hy,map_zero];exact hc) hm.1 hn.1
  rw [hm.2,hn.2,hx,hy,←B.eval,←A.eval] at H
  exact H

end Debye.Pins
