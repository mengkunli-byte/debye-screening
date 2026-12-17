import DBBondLimit

/-! Compactly supported Dirichlet trials vanish on the lattice frame
once the mesh is small enough, even with the rounded box. -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.Grid
variable {q : Square}

lemma wall_offset {N : ℕ} (hN : 0 < N) (i : Fin (order q N))
    (hi : i.val=0 ∨ i.val+1=order q N) :
    q.radius - mesh N ≤ |((i.val:ℝ)+1/2-(order q N:ℝ)/2)*mesh N| := by
  have hn : (0:ℝ) < N := by positivity
  have ht : q.radius - mesh N ≤ (⌊q.radius*N⌋₊:ℝ)*mesh N := by
    rw [sub_le_iff_le_add,← add_one_mul,mesh,← div_eq_mul_inv,le_div_iff₀ hn]
    exact (Nat.lt_floor_add_one _).le
  have ho : (order q N:ℝ) = 2*(⌊q.radius*N⌋₊:ℝ)+1 := by simp [order]
  apply ht.trans
  rcases hi with hi|hi
  · apply le_trans _ (neg_le_abs _)
    rw [hi,ho,Nat.cast_zero]
    exact le_of_eq (by ring)
  · have he : (i.val:ℝ)+1=order q N := by exact_mod_cast hi
    apply le_trans _ (le_abs_self _)
    rw [show (i.val:ℝ) = order q N - 1 by linarith,ho]
    exact le_of_eq (by ring)

lemma wall_far {N : ℕ} (hN : 0 < N) (i : Site (order q N))
    (hi : groundedEnds i ≠ 0) : q.radius-mesh N ≤ ‖location q.center (mesh N) i-q.center‖ := by
  have h : (i.1.val = 0 ∨ i.1.val+1=order q N) ∨ (i.2.val = 0 ∨ i.2.val+1=order q N) := by
    unfold groundedEnds at hi
    split_ifs at hi <;> omega
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs]
  simp only [location,add_sub_cancel_left]
  exact h.elim (fun e => (wall_offset hN i.1 e).trans (le_max_left ..))
    (fun e => (wall_offset hN i.2 e).trans (le_max_right ..))

lemma margin {u : Test} (h : tsupport u.1 ⊆ q.inside) :
    ∃ C, C < q.radius ∧ ∀ x ∈ tsupport u.1, ‖x-q.center‖ ≤ C := by
  rcases (tsupport u.1).eq_empty_or_nonempty with he|he
  · exact ⟨0,q.pos,by simp [he]⟩
  obtain ⟨x,hx,hmax⟩ :=
    u.2.2.exists_isMaxOn he (f:=fun x => ‖x-q.center‖) (by fun_prop)
  exact ⟨_,h hx,fun _ hy => hmax hy⟩

lemma no_mass {b : Wall} (d : ℝ) (u : Test) (hu : allowed b q u) :
    ∀ᶠ N in atTop, ∀ i : Site (order q N),
      (box (order q N) d 0 0 b).mass i * (pick q.center (mesh N) u i)^2 = 0 := by
  by_cases hb : b = .D
  · obtain ⟨C,hC,h⟩ := margin (hu hb)
    filter_upwards [mesh_zero.eventually (gt_mem_nhds (sub_pos.mpr hC)),
      eventually_gt_atTop 0] with N hn hN i
    by_cases hi : groundedEnds i = 0
    · simp [box,hb,hi]
    have he : pick q.center (mesh N) u i = 0 :=
      image_eq_zero_of_notMem_tsupport (f:=u.1) fun ht =>
        (not_lt_of_ge ((wall_far hN i hi).trans (h _ ht))) (by linarith)
    rw [he,zero_pow (by decide),mul_zero]
  · exact Eventually.of_forall fun _ _ => by simp [box,hb]

lemma pick_energy {b : Wall} {d : ℝ} (hd : 0 < d) (u : Test) (hu : allowed b q u) :
    ∀ᶠ N in atTop, (box (order q N) d 0 0 b).q (pick q.center (mesh N) u) ≤ forward q d u N := by
  filter_upwards [no_mass d u hu,eventually_gt_atTop 0] with N hm hN
  rw [RealBox.q, sum_eq_zero (fun i _ => hm i),zero_add,←mul_sum]
  have h : 0 < stiffness d := by unfold stiffness; positivity
  exact mul_le_mul_of_nonneg_left (bond_upper q.center
    (show 0 < mesh N by unfold mesh; positivity) u) h.le

end Debye.Grid
