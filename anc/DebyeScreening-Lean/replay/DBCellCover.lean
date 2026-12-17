import DBGridL2
import DBGridTilt

/-! Inside/outside tests on the physical cells with a floor in their side count. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye.Grid
variable {n : ℕ} {a : ℝ}

lemma strip_covers {x o : ℝ} (ha : 0 < a) (hx : 2 * |x-o| < (n:ℝ) * a) :
    ∃ i : Fin n, x ∈ Set.Ico (o + ((i.val:ℝ)+1/2-n/2)*a-a/2)
      (o + ((i.val:ℝ)+1/2-n/2)*a+a/2) := by
  let z := (x-o)/a+(n:ℝ)/2
  have he : z * a = (x-o) + n/2*a := by
    unfold z; rw [add_mul,div_mul_cancel₀ _ ha.ne']
  have h : 0 < z := pos_of_mul_pos_left
    (show 0 < z*a by linarith [neg_le_abs (x-o)]) ha.le
  have hz : z < (n:ℝ) := lt_of_mul_lt_mul_right
    (by linarith [le_abs_self (x-o)]) ha.le
  refine ⟨⟨⌊z⌋₊,Nat.floor_lt h.le |>.mpr hz⟩,?_⟩
  have h₁ := mul_le_mul_of_nonneg_right (Nat.floor_le h.le) ha.le
  have h₂ := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one z) ha
  simp only [Set.mem_Ico]
  constructor <;> linarith

lemma covers (o : Plane) {x : Plane} (ha : 0 < a) (hx : 2 * ‖x-o‖ < (n:ℝ)*a) :
    ∃ i : Site n, x ∈ cell o a i := by
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs] at hx
  obtain ⟨i,hi⟩ := strip_covers (o:=o.1) (x:=x.1) (n:=n) ha (by
    linarith [le_max_left |x.1-o.1| |x.2-o.2|])
  obtain ⟨j,hj⟩ := strip_covers (o:=o.2) (x:=x.2) (n:=n) ha (by
    linarith [le_max_right |x.1-o.1| |x.2-o.2|])
  exact ⟨(i,j),hi,hj⟩

lemma inside_cells (q : Square) {x : Plane} (hx : x ∈ q.inside) :
    ∀ᶠ N in atTop, ∃ i : Site (order q N), x ∈ cell q.center (mesh N) i := by
  change ‖x-q.center‖ < q.radius at hx
  filter_upwards [eventually_gt_atTop 0,mesh_zero.eventually
    (gt_mem_nhds (sub_pos.mpr hx))] with N hN hn
  have ht : (0:ℝ) < N := by positivity
  apply covers _ (show 0 < mesh N by unfold mesh; positivity)
  have h : 2*q.radius < ((order q N:ℝ)+1)*mesh N := by
    rw [mesh, ← div_eq_mul_inv,lt_div_iff₀ ht,order]
    push_cast
    linarith [Nat.lt_floor_add_one (q.radius * N)]
  linarith

lemma outside_cells (q : Square) {x : Plane} (hx : q.radius < ‖x-q.center‖) :
    ∀ᶠ N in atTop, ∀ i : Site (order q N), x ∉ cell q.center (mesh N) i := by
  filter_upwards [eventually_gt_atTop 0,mesh_zero.eventually
    (gt_mem_nhds (sub_pos.mpr hx))] with N hN hn i hi
  have h := cell_subset q hN i (a:=x) (by simpa [mesh] using hi)
  change ‖x-q.center‖ < q.radius + 1 / (N:ℝ) at h
  rw [one_div] at h
  unfold mesh at hn
  linarith

lemma location_inside (q : Square) (N : ℕ) (hN : 0 < N) (i : Site (order q N)) :
    location q.center (mesh N) i ∈ q.closed := by
  have hp : (0:ℝ) < N := by positivity
  have hr : ‖location q.center (mesh N) i - q.center‖ ≤ q.radius := by
    rw [Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs]
    simp only [location,add_sub_cancel_left]
    have h (j : Fin (order q N)) :
        |((j.val:ℝ)+1/2-(order q N:ℝ)/2)*mesh N| ≤ q.radius := by
      have hl : (j.val:ℝ) ≤ 2*⌊q.radius*N⌋₊ := by
        have : j.val ≤ 2*⌊q.radius*N⌋₊ := Nat.le_of_lt_succ j.isLt
        exact_mod_cast this
      rw [abs_le,mesh,← div_eq_mul_inv,le_div_iff₀ hp,div_le_iff₀ hp,show (order q N:ℝ) = 2 * (⌊q.radius*N⌋₊:ℝ)+1 by simp [order]]
      constructor <;> linarith [Nat.floor_le (mul_nonneg q.pos.le hp.le),Nat.cast_nonneg (α:=ℝ) j.val]
    exact ⟨h _,h _⟩
  exact hr

end Debye.Grid
