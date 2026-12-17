import DBPressureTail

/-! Tiling an arbitrary translated square by integer dilates of one cell.
The missing open seams have area zero. -/
open MeasureTheory Filter Topology Set Finset
open scoped Classical
noncomputable section
namespace Debye.Press
open Grid Energy Marks Angular
variable {r : ℕ} {q Q : Square} {w : Weight}

def tile (q Q : Square) {r : ℕ} (i : Site r) : Square :=
  ⟨location Q.center (edge q) i, q.radius,q.pos⟩

lemma tile_out (hR : Q.radius = (r:ℝ) * q.radius) (i : Site r) :
    Outer (tile q Q i) Q := by
  have h (a : Fin r) : |((a.val:ℝ)+1/2-r/2)*(2*q.radius)| ≤ Q.radius - q.radius := by
    have ht : (a.val:ℝ)+1 ≤ r := by exact_mod_cast a.isLt
    rw [abs_le,hR]
    constructor <;> linarith [mul_le_mul_of_nonneg_right ht q.pos.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) a.val) q.pos.le]
  rw [Outer,add_comm,←le_sub_iff_add_le]
  simp only [tile,location,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,add_sub_cancel_left,
    Real.norm_eq_abs,max_le_iff]
  exact ⟨h _,h _⟩

lemma axial (q : Square) {a b : Fin r} {x o : ℝ}
    (ha : |x - (o + ((a.val:ℝ) + 1/2 - r/2)*edge q)| < q.radius)
    (hb : |x - (o + ((b.val:ℝ) + 1/2 - r/2)*edge q)| < q.radius) : a=b := by
  suffices h : ∀ i j : Fin r, |x - (o + ((i.val:ℝ) + 1/2 - r/2)*edge q)| < q.radius →
      |x - (o + ((j.val:ℝ) + 1/2 - r/2)*edge q)| < q.radius → ¬i<j by
    exact le_antisymm (le_of_not_gt (h b a hb ha)) (le_of_not_gt (h a b ha hb))
  intro i j hi hj hij
  have hh : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hij
  rw [abs_lt,edge] at hi hj
  linarith [mul_le_mul_of_nonneg_right hh q.pos.le]

lemma separate (q Q : Square) (r : ℕ) :
    Pairwise (Function.onFun Disjoint fun i : Site r => (tile q Q i).inside) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro x hi hj
  simp only [Square.inside,mem_ofPred_eq,tile,location,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    Real.norm_eq_abs,max_lt_iff] at hi hj
  exact hij (Prod.ext (axial q hi.1 hj.1) (axial q hi.2 hj.2))

lemma vol_ne (q : Square) : volume q.inside ≠ ⊤ := by
  simpa only [area, Measure.restrict_apply_univ] using measure_ne_top (area q) univ

lemma covering (hR : Q.radius = (r:ℝ)*q.radius) :
    ∀ᵐ x ∂area Q, ∃ i : Site r, x ∈ (tile q Q i).inside := by
  let U := ⋃ i : Site r, (tile q Q i).inside
  have hm : MeasurableSet U := MeasurableSet.iUnion fun i => inside_meas _
  have hs : U ⊆ Q.inside := iUnion_subset fun i => (tile_out hR i).inside
  have hv : volume.real U = volume.real Q.inside := by
    rw [measureReal_iUnion_fintype (separate q Q r) (fun i => inside_meas _)
      (fun i => vol_ne _)]
    simp only [region_mass,edge,tile,hR,sum_const,card_univ,Site,Fintype.card_prod,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
    ring
  have he : volume (Q.inside \ U) = 0 :=
    (measureReal_eq_zero_iff (ne_top_of_le_ne_top (vol_ne Q) (measure_mono sdiff_subset))).mp
      (by rw [measureReal_sdiff hs hm (vol_ne Q),hv,sub_self])
  rw [area,ae_restrict_iff' (inside_meas Q)]
  filter_upwards [compl_mem_ae_iff.mpr he] with x hx h
  have : x ∈ U := by by_contra h'; exact hx ⟨h,h'⟩
  exact mem_iUnion.mp this

def piece (q : Square) (w : Weight) : Weight where
  toFun := q.inside.indicator w.toFun
  bdd := by
    obtain ⟨B,hB⟩ := w.bdd
    refine ⟨B,fun y => ?_⟩
    by_cases h : y ∈ q.inside
    · rw [indicator_of_mem h]; exact hB _
    · rw [indicator_of_notMem h,norm_zero]; exact (norm_nonneg _).trans (hB y)
  meas := w.meas.indicator (inside_meas q)
  compact := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall q.center q.radius) ?_
    intro x h
    rw [Metric.mem_closedBall,dist_eq_norm]
    by_contra! he
    exact h (indicator_of_notMem (s:=q.inside) (a:=x) (not_lt_of_ge he.le) w.toFun)

lemma piece_out (q : Square) (w : Weight) (x : Plane) (hx : x ∉ q.inside) :
    piece q w x = 0 := indicator_of_notMem hx _

lemma piece_in (q : Square) (w : Weight) (x : Plane) (hx : x ∈ q.inside) :
    piece q w x = w x := indicator_of_mem hx _

lemma piece_pos (q : Square) (hw : Positive w) : Positive (piece q w) := by
  intro x
  by_cases h : x ∈ q.inside
  · rw [piece_in q w x h]; exact hw x
  · simp [piece_out q w x h]

lemma assemble (hR : Q.radius = (r:ℝ)*q.radius) (w : Weight) :
    ∀ᵐ x ∂area Q, w x = ∑ i : Site r,piece (tile q Q i) w x := by
  filter_upwards [covering hR] with x hx
  obtain ⟨i,hi⟩ := hx
  rw [sum_eq_single_of_mem i (mem_univ _) fun j _ hj =>
    piece_out _ _ _ (Set.disjoint_left.mp (separate q Q r (Ne.symm hj)) hi), piece_in _ _ _ hi]

lemma sum_mass (hR : Q.radius = (r:ℝ)*q.radius) (w : Weight) :
    ∑ i : Site r,(∫ x in (tile q Q i).inside,(w x).re) = ∫ x in Q.inside, (w x).re := by
  have h : ∀ᵐ x ∂area Q,(w x).re = ∑ i : Site r, (piece (tile q Q i) w x).re := by
    filter_upwards [assemble hR w] with x hx
    rw [hx,Complex.re_sum]
  rw [integral_congr_ae h,integral_finsetSum (f:=fun i x => (piece (tile q Q i) w x).re)
    _ (fun i _ => wt_int Q _)]
  apply sum_congr rfl
  intro i _
  let S := (tile q Q i).inside
  have eq : (fun x => (piece (tile q Q i) w x).re) = S.indicator fun x => (w x).re := by
    funext x
    by_cases hh : x ∈ S
    · rw [indicator_of_mem hh,piece_in _ _ _ hh]
    · rw [indicator_of_notMem hh,piece_out _ _ _ hh,Complex.zero_re]
  rw [eq,setIntegral_indicator (inside_meas _),inter_eq_self_of_subset_right (tile_out hR i).inside]

end Debye.Press
