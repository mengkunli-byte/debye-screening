import DBMotionRaw
import DBWeight

/-! Squeeze translated, reflected or rotated P insertions between ordinary
axis-aligned exhaustion moments. No rotated-volume limit is postulated. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.Motion
open Grid Marks

variable {d z : ℝ} {q Q : Square} {μ ρ : Law} {ν : Family} {Z : Partitions}
  {k : ℕ} (T : Motion)

lemma positive {w : Weight} (hw : Positive w) : Positive (T.pullW w) :=
  fun x => hw (T x)

lemma window_pos (q : Square) : Positive q.window := by
  intro x
  by_cases hx : x ∈ q.inside <;> simp [Square.window,hx]

lemma transport_le (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1)
    (hz : 0 < z) (s : Fin k → Bool) (w : Fin k → Weight) (hw : ∀ i, Positive (w i))
    (hQ : ∀ x, T x ∈ q.inside → x ∈ Q.inside)
    (hwq : ∀ i, tsupport (w i).toFun ⊆ q.inside) :
    (∫ a,vertexProd s w a ∂ν .P q).re ≤
      (∫ a,vertexProd s (fun i => T.pullW (w i)) a ∂ν .P Q).re := by
  obtain ⟨τ,h,_,_,hq⟩ := (hf .P q).raw
  obtain ⟨ρ,j,_,_,hr⟩ := (hf .P Q).raw
  have := h.normalized.2
  have := j.normalized.2
  have ht := MarkTransport.tilted (W:=fun w => T.pullW (mask q w)) (fun s w => T.raw_transport h j hd hd1 hQ s w) (h.hasExp hd hd1)
    (j.hasExp hd hd1) z q.window s w
  have he (i : Fin k) : mask q (w i) = w i := mask_eq fun x hx =>
    image_eq_zero_of_notMem_tsupport (mt (@hwq i x) hx)
  simp only [he,mask_window] at ht
  rw [hq,hr,ht]
  apply j.profile_mono hd hd1 hz s _ (fun i => T.positive (hw i))
    (T.positive (window_pos _)) (window_pos _)
  intro x
  rw [pullW_apply]
  by_cases hx : T x ∈ q.inside
  · simp [Square.window,hx,hQ x hx]
  · simp [Square.window,hx]; exact (window_pos Q x).2

lemma covers (q : Square) :
    ∀ᶠ Q in Square.exhaust, ∀ x, T x ∈ q.inside → x ∈ Q.inside := by
  have hc : IsCompact q.closed := by
    simpa [Square.closed,Metric.closedBall,dist_eq_norm] using isCompact_closedBall q.center q.radius
  filter_upwards [Square.eventual_cover (hc.image T.homeo.symm.continuous)] with Q h x hx
  exact h ⟨T x,(show ‖T x - q.center‖ < q.radius from hx).le,T.homeo.symm_apply_apply x⟩

lemma positive_le (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1)
    (hz : 0 < z) (hm : VertexMoments (ν .P) μ)
    (s : Fin k → Bool) (w : Fin k → Weight) (hw : ∀ i, Positive (w i)) :
    (∫ a,vertexProd s w a ∂μ).re ≤
      (∫ a,vertexProd s (fun i => T.pullW (w i)) a ∂μ).re := by
  refine le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (hm k s w).2.2) ?_
  filter_upwards [eventually_all.mpr (fun i => Square.eventual_cover (w i).compact)] with q hq
  refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
    (hm k s (fun i => T.pullW (w i))).2.2) ?_
  filter_upwards [T.covers q] with Q hQ
  exact T.transport_le hf hd hd1 hz s w hw hQ hq

lemma positive_eq (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1)
    (hz : 0 < z) (hc : Data ν) (hm : VertexMoments (ν .P) μ)
    (s : Fin k → Bool) (w : Fin k → Weight) (hw : ∀ i, Positive (w i)) :
    (∫ a,vertexProd s w a ∂μ) =
      ∫ a,vertexProd s (fun i => T.pullW (w i)) a ∂μ := by
  have him (u : Fin k → Weight) (hu : ∀ i, Positive (u i)) :
      (∫ a,vertexProd s u a ∂μ).im = 0 := by
    refine tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp
      (hm k s u).2.2) (tendsto_const_nhds.congr ?_)
    intro q'
    change 0 = (∫ a,vertexProd s u a ∂ν .P q').im
    rw [hc.real_mean s u hu,Complex.ofReal_im]
  apply Complex.ext
  · apply le_antisymm (T.positive_le hf hd hd1 hz hm s w hw)
    obtain ⟨B,hB⟩ := rigid T.homeo.symm T.homeo.symm.surjective
      (fun x y => by
        have h := T.sep_eq (T.homeo.symm x) (T.homeo.symm y)
        change sep (T.homeo _) (T.homeo _) = _ at h
        simpa using h.symm)
    have h := B.positive_le hf hd hd1 hz hm s _ (fun i => T.positive (hw i))
    have he (i : Fin k) : B.pullW (T.pullW (w i)) = w i := by
      apply weight_ext
      intro x
      rw [pullW_apply,pullW_apply,hB]
      exact congrArg (w i) (T.homeo.apply_symm_apply x)
    simpa only [he] using h
  · rw [him w hw,him _ (fun i => T.positive (hw i))]

lemma moments (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1)
    (hz : 0 < z) (hc : Data ν) (hm : VertexMoments (ν .P) μ) :
    MarkTransport T.pullW μ μ := by
  intro k s w
  have h (u : Fin k → Weight) : (∫ a,vertexProd s u a ∂μ) =
      ∑ t : Fin k → Tag, (∏ i, signed (coeff (t i)) (s i)) *
        ∫ a,vertexProd s (fun i => part (t i) (u i)) a ∂μ := by
    have hl := (hm k s u).2.2
    simp_rw [hc.expand s u hf] at hl
    exact tendsto_nhds_unique hl (tendsto_finsetSum _ (fun t _ =>
      ((hm k s (fun i => part (t i) (u i))).2.2).const_mul _))
  rw [h w,h (fun i => T.pullW (w i))]
  exact Finset.sum_congr rfl fun t _ => congrArg (_ * ·)
    (T.positive_eq hf hd hd1 hz hc hm s (fun i => part (t i) (w i)) (fun _ => part_positive _ _))

end Debye.Motion
