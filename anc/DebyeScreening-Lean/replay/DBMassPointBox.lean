import DBRatioSubBox
import DBMassPointLift
import DBRatioInject

open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Mass
open Grid RealBox Pins
variable {n k N : ℕ} {d A t : ℝ}


lemma with_mass (x : Heights n) :
    (box n d A t .D).q x =
      (box n d 0 0 .D).q x + t * ∑ i,(x i)^2 := by
  simp only [q,box,zero_add,add_mul,sum_add_distrib,←mul_sum]
  ring

lemma pin_restrict (P : SquareBlock n k) (hd : 0<d) (ha : 0≤A) (ht : 0<t)
    (i : Site k) :
    (∫x,pay i x ∂(box k d A t .D).law) ≤
      ∫x,pay (P.put i) x ∂(box n d A t .D).law := by
  let B := box n d A t .D
  let X := box k d A t .D
  have hg : B.Grounded := grounded n d A t .D hd ht.le (Or.inl rfl)
  have hw (x : Heights k) : B.weight (Reindex.send P.put x) =
      Real.exp (B.phaseSum 0 - X.phaseSum 0) * X.weight x := by
    rw [weight,weight,←Real.exp_add,Reindex.phase P.put B X (fun _ => rfl)]
    have he : Reindex.send P.put x = P.inject x := by
      funext j
      by_cases hj : j ∈ P.points
      · obtain ⟨y,_,rfl⟩ := mem_map.mp hj
        simp
      rw [P.inject_out x j hj,Reindex.send_zero]
      rintro ⟨y,rfl⟩
      exact hj (mem_map_of_mem _ (mem_univ _))
    have hq : B.q (Reindex.send P.put x) = X.q x := by
      unfold B X
      rw [with_mass,with_mass (A:=A) (t:=t) x,
        Reindex.support_sum P.put (fun _ a => a^2) (by simp) x,
        he,P.q_inject d 0 0]
    rw [hq]
    congr 1
    ring
  have he := Reindex.probe_renamed P.put _ (Real.exp_pos _).ne' hw (pay (P.put i))
  have hm (x : Heights k) : pay (P.put i) (Reindex.send P.put x) = pay i x := by
    simp [pay]
  simp_rw [hm] at he
  exact he.symm.trans_le (pay_cut hg (fun _ => ha) P.points (P.put i))

lemma pay_sum (j : Site n) (x : Heights n) :
    1 - Real.cos (fieldSum (Pi.single j 1) x) = pay j x := by
  simp [fieldSum,Pi.single_apply,ite_mul,pay]

lemma pad_restrict (P : SquareBlock n k) (hd : 0<d) (ha : 0≤A) (ht : 0<t)
    (i : Site k) :
    (∫x,pay (P.put i) x ∂(box n d A t .D).law) ≤
      ∫x,pay i x ∂(box k d A t .N).law := by
  have h : Restore (box n d A t .N) (box n d A t .D) :=
    restore_of (grounded n d A t .N hd ht.le (Or.inr ht))
      (grounded n d A t .D hd ht.le (Or.inl rfl)) (fun _ => ha) rfl rfl
      (Subset.refl _) (fun i => by have := stiffness_pos hd; simp [box]; positivity)
  let u : Heights n := Pi.single (P.put i) 1
  have hu (j : Site n) (hj : j ∉ P.points) : u j = 0 := by
    have : j ≠ P.put i := fun he => hj (he ▸ mem_map_of_mem _ (mem_univ _))
    simp [u,this]
  have h1 := (h.loss u angle_ok).trans (subbox_loss P _ hd ha ht (Subset.refl _)
    (fun _ h _ _ => h) (fun _ => by simp [box]) rfl (fun _ => rfl) u hu angle_ok)
  have hu' : u ∘ P.put = Pi.single i (1:ℝ) := by
    funext j
    simp [u,Pi.single_apply]
  rw [hu'] at h1
  unfold u at h1
  simp_rw [pay_sum] at h1
  exact h1

def middle (hN : 0<N) : Site N :=
  (⟨N / 2,by omega⟩,⟨N / 2,by omega⟩)

lemma pay_law {b : Wall} (h : (box n d A t b).Grounded) (i : Site n) :
    (∫ x,pay i x ∂(box n d A t b).law) =
      1 - ∫ x,Real.cos (x i) ∂(box n d A t b).law := by
  have := (box n d A t b).prob h
  have hi : Integrable (fun x : Heights n => Real.cos (x i)) (box n d A t b).law :=
    (integrable_const (1:ℝ)).mono' (by apply Continuous.aestronglyMeasurable; fun_prop)
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (x i))
  unfold pay
  rw [integral_sub (integrable_const _) hi]
  simp

theorem pad_single (hN : 0<N) (hd : 0<d) (ha : 0≤A) (ht : 0<t)
    (p : Site n) :
    (∫x,Real.cos (x p) ∂(box n d A t .N).law) ≤
      ∫x,Real.cos (x (middle hN)) ∂(box N d A t .D).law := by
  let P : SquareBlock (n+2*N) n := ⟨(N,N),by dsimp;omega,by dsimp;omega⟩
  let Q : SquareBlock (n+2*N) N := ⟨(N+p.1.val-N/2,N+p.2.val-N/2),
    by dsimp;omega,by dsimp;omega⟩
  have he : Q.put (middle hN) = P.put p := by
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · change N+p.1.val-N/2+N/2 = N+p.1.val; omega
    · change N+p.2.val-N/2+N/2 = N+p.2.val; omega
  have hh := pin_restrict Q hd ha ht (middle hN)
  rw [he] at hh
  have h := hh.trans (pad_restrict P hd ha ht p)
  rw [pay_law (grounded _ _ _ _ _ hd ht.le (Or.inl rfl)),
    pay_law (grounded _ _ _ _ _ hd ht.le (Or.inr ht))] at h
  linarith only [h]

end Debye.Mass
