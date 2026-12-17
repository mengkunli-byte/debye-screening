import DBRatioMean
open Finset
noncomputable section
namespace Debye.Grid
open Onsager Poisson
variable {Q R : Square} {j k n : ℕ} {s : Fin j}
    {P : SquareBlock (order Q j) k} {q d : ℝ}

lemma SquareBlock.image (T : SquareBlock n k) (v : Site k) :
    T.put v ∈ T.points :=
  mem_map.mpr ⟨v,mem_univ _,rfl⟩

lemma SquareBlock.putX (T : SquareBlock n k) (v : Site k) :
    (T.put v).1.val = T.lo.1 + v.1.val := rfl

lemma SquareBlock.putY (T : SquareBlock n k) (v : Site k) :
    (T.put v).2.val = T.lo.2 + v.2.val := rfl

lemma Panel.midpoint (h : Panel Q R s P) (hk : k = edgeLen R s) :
    (P.lo.1:ℤ) + depth R s = (mid Q R j).1 + 1 ∧
    (P.lo.2:ℤ) + depth R s = (mid Q R j).2 + 1 := by
  have hk' : 0 < k := s.pos.trans_le h.lower
  have h1 := (exact_inner Q R s _).mp ((h.sites _).mpr
    (P.image (⟨0,hk'⟩,⟨0,hk'⟩)))
  have h2 := (exact_inner Q R s _).mp ((h.sites _).mpr
    (P.image (⟨k-1,by omega⟩,⟨k-1,by omega⟩)))
  simp only [SquareBlock.putX,SquareBlock.putY,Nat.add_zero,
    ← le_sub_iff_add_le',max_le_iff,abs_le] at h1 h2
  unfold edgeLen at hk
  omega

lemma Panel.margin_of (h : Panel Q R s P) (hk : k = edgeLen R s) {i : Site k}
    (hi : distCell Q R j (P.put i) ≤ R.radius + 1) :
    j/8 ≤ i.1.val ∧ i.1.val+j/8 < k ∧
    j/8 ≤ i.2.val ∧ i.2.val+j/8 < k := by
  have hm := h.midpoint hk
  let t : ℤ := 1 + max |((P.put i).1.val:ℤ)-(mid Q R j).1|
    |((P.put i).2.val:ℤ)-(mid Q R j).2|
  have ht : 0 ≤ t := by unfold t; positivity
  have hte : (t.toNat:ℝ) = 1 + Poisson.dist (node (P.put i)) (mid Q R j) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg ht]
    simp [Poisson.dist,node,t]
  have hJ : 0 < (j:ℝ) := by exact_mod_cast s.pos
  have hh := h.deep hi
  rw [level,mesh,←hte,←div_eq_mul_inv,div_le_iff₀ hJ] at hh
  have hj : (↑(j/8:ℕ):ℝ)*8 ≤ j := by exact_mod_cast Nat.div_mul_le_self j 8
  have hu : t.toNat+j/8 ≤ depth R s := by
    refine Nat.le_floor ?_
    rw [Nat.cast_add]
    have hr : R.radius + 2 ≤ patchRadius R s := le_add_of_nonneg_right (by positivity)
    linarith only [hj,hh,hJ,mul_le_mul_of_nonneg_right hr hJ.le]
  have hu' : t + (j/8:ℕ) ≤ depth R s := by omega
  unfold t at hu'
  rw [← le_sub_iff_add_le,← le_sub_iff_add_le',max_le_iff,abs_le,abs_le] at hu'
  simp only [SquareBlock.putX,SquareBlock.putY] at hu'
  unfold edgeLen at hk
  omega

lemma axis_center (l : ℕ) (q : ℝ) (he : q < 1) (hp : 0 ≤ q) {i : Fin (2*l+1)}
    (hi : i.val = l) :
    Onsager.side q i ≤ 5 := by
  have h0 : Nat.dist 0 i.val = l := by rw [hi,Nat.dist];omega
  have h1 : Nat.dist (2*l+1-1) i.val = l := by rw [hi,Nat.dist];omega
  have hu : unitPower q (2*l+1) l ≤ 2 := by
    unfold unitPower
    refine (Real.rpow_le_rpow (by positivity) ?_ hp).trans
      (Real.rpow_le_self_of_one_le (by norm_num) he.le)
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith
  unfold Onsager.side Onsager.axis
  rw [h0,h1]
  linarith

theorem Panel.nest (h : Panel Q R s P) (hk : k = edgeLen R s) (hd : 0 < d)
    (hq : d < q) (he : q < 1) {i : Site k}
    (hi : distCell Q R j (P.put i) ≤ R.radius + 1) :
    ∃ (m : ℕ) (T : SquareBlock k m) (r : Site m),
        T.put r = i ∧ Anchor.Peak r (mesh j) d q ∧
        ∀ v ∈ T.points, level Q R j (P.put v) ≤ R.radius + 7/4 := by
  let l := j/8
  have hm := h.margin_of hk hi
  let T : SquareBlock k (2*l+1) :=
    ⟨(i.1.val-l,i.2.val-l),by dsimp [l];omega,by dsimp [l];omega⟩
  let r : Site (2*l+1) := (⟨l,by omega⟩,⟨l,by omega⟩)
  have hr : T.put r = i := Prod.ext (Fin.ext (by simp only [SquareBlock.putX,T,r,l];omega))
    (Fin.ext (by simp only [SquareBlock.putY,T,r,l];omega))
  have hJ : 0 < (j:ℝ) := by exact_mod_cast s.pos
  refine ⟨_,T,r,hr,⟨hd,hq,he,by unfold mesh; positivity,?_,?_,?_⟩,?_⟩
  · rw [mesh,←div_eq_mul_inv,le_div_iff₀ hJ]
    have hu : (j:ℝ) ≤ 8*(↑(2*l+1:ℕ):ℝ) := by exact_mod_cast (show j ≤ 8*(2*l+1) by unfold l;omega)
    linarith
  · rw [mesh,←div_eq_mul_inv,div_le_iff₀ hJ,one_mul]
    have := h.scale
    exact_mod_cast (show 2*l+1 ≤ j by unfold l;omega)
  · have hp := hd.trans hq
    unfold walls
    exact (add_le_add (axis_center l q he hp.le (i:=r.1) rfl)
      (axis_center l q he hp.le (i:=r.2) rfl)).trans (by norm_num : (5:ℝ)+5 ≤ 10)
  intro v hv
  have hv' := (T.inside _).mp hv
  simp only [T] at hv'
  have hd' : Poisson.dist (node v) (node i) ≤ (l:ℝ) := by
    simp only [Poisson.dist,node,Int.cast_natCast,max_le_iff,abs_le]
    have h₁ : i.1.val ≤ v.1.val + l := by unfold l at *;omega
    have h₂ : v.1.val ≤ i.1.val + l := by unfold l at *;omega
    have h₃ : i.2.val ≤ v.2.val + l := by unfold l at *;omega
    have h₄ : v.2.val ≤ i.2.val + l := by unfold l at *;omega
    exact ⟨⟨by linarith [show (i.1.val:ℝ) ≤ v.1.val + (l:ℝ) by exact_mod_cast h₁],
      by linarith [show (v.1.val:ℝ) ≤ i.1.val + (l:ℝ) by exact_mod_cast h₂]⟩,
      ⟨by linarith [show (i.2.val:ℝ) ≤ v.2.val + (l:ℝ) by exact_mod_cast h₃],
      by linarith [show (v.2.val:ℝ) ≤ i.2.val + (l:ℝ) by exact_mod_cast h₄]⟩⟩
  have hl : (l:ℝ)*mesh j ≤ 1/8 := by
    rw [mesh,←div_eq_mul_inv,div_le_iff₀ hJ]
    have hh : (l:ℝ)*8 ≤ j := by exact_mod_cast Nat.div_mul_le_self j 8
    linarith
  have hv' := level_le Q R (P.put i) (P.put v)
  rw [P.point_dist] at hv'
  linarith only [hv',hl,h.deep hi,mul_le_mul_of_nonneg_right hd' (by unfold mesh; positivity : 0 ≤ mesh j)]

end Debye.Grid
