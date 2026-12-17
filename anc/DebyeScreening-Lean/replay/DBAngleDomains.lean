import DBAnglePass

/-! The boundary comparisons, now on the actual continuum family. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye
open Angular
variable {d z : ℝ} {ν : Family} {Z : Partitions} {Q R : Square} {k : ℕ}

theorem finiteFamily.order_N (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1)
    (hz : 0 < z) (ho : Outer Q R) (s : Fin k → Bool) (w : Fin k → Weight)
    (hw : ∀ i,Marks.Positive (w i)) (hs : ∀ i y,y ∉ Q.inside → w i y = 0) :
    Marks.mean s w (ν .N Q) ≤ Marks.mean s w (ν .N R) := by
  obtain ⟨ρ,h,_,_,e⟩ := (hf .N Q).raw
  obtain ⟨τ,j,_,_,e'⟩ := (hf .N R).raw
  rw [e,e']
  obtain ⟨Ω,m,μ,X,V,hg,hv,rfl⟩ := expose h
  obtain ⟨Ψ,n,σ,Y,W,hh,hy,rfl⟩ := expose j
  refine le_of_tendsto_of_tendsto (marks_full hg hv hd hd1 z s w)
    (marks_inner hh hy hd hd1 z ho s hs) ?_
  filter_upwards with i
  have he := smallRadius_pos i
  refine raw_mean_le hg hh he hw s Q (t_int hg he z) (r_int hh he z Q) fun y hq => ?_
  exact increase hg hh hd he (Cuts.expand ho)
    (packets_fits _ _ s he hq (fun l => ho.core _ (hq l))) (const_prof ..)
    (fun _ => mul_nonneg (Real.rpow_nonneg he.le _) hz.le) (ho.core _)

theorem finiteFamily.order_D (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1)
    (hz : 0 < z) (ho : Outer Q R) (s : Fin k → Bool) (w : Fin k → Weight)
    (hw : ∀ i,Marks.Positive (w i)) (hs : ∀ i y,y ∉ Q.inside → w i y = 0) :
    Marks.mean s w (ν .D R) ≤ Marks.mean s w (ν .D Q) := by
  obtain ⟨ρ,h,_,_,e⟩ := (hf .D Q).raw
  obtain ⟨τ,j,_,_,e'⟩ := (hf .D R).raw
  rw [e,e']
  obtain ⟨Ω,m,μ,X,V,hg,hv,rfl⟩ := expose h
  obtain ⟨Ψ,n,σ,Y,W,hh,hy,rfl⟩ := expose j
  refine le_of_tendsto_of_tendsto (marks_inner hh hy hd hd1 z ho s hs)
    (marks_full hg hv hd hd1 z s w) ?_
  filter_upwards with i
  have he := smallRadius_pos i
  refine raw_mean_le hh hg he hw s Q (r_int hh he z Q) (t_int hg he z) fun y hq => ?_
  exact guard_order hh hg hd he ho (packets_fits _ _ s he (fun l => ho.core _ (hq l)) hq)
    (const_prof ..) (fun _ => mul_nonneg (Real.rpow_nonneg he.le _) hz.le)

theorem finiteFamily.order (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1)
    (hz : 0 < z) (s : Fin k → Bool) (w : Fin k → Weight) (hw : ∀ i,Marks.Positive (w i)) :
    ∀ᶠ q in Square.exhaust,
      (∀ b, Marks.mean s w (ν .N q) ≤ Marks.mean s w (ν b q) ∧
        Marks.mean s w (ν b q) ≤ Marks.mean s w (ν .D q)) ∧
      (∀ᶠ r in Square.exhaust, Marks.mean s w (ν .N q) ≤ Marks.mean s w (ν .N r) ∧
        Marks.mean s w (ν .D r) ≤ Marks.mean s w (ν .D q)) := by
  filter_upwards [eventually_all.mpr (fun i => Square.eventual_cover (w i).compact)] with Q hQ
  refine ⟨fun b => hf.order_walls hd hd1 hz Q b s w hw, ?_⟩
  filter_upwards [Outer.eventually Q] with R ho
  have hs (i) (y) (hy : y ∉ Q.inside) : w i y = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (@hQ i y) hy)
  exact ⟨hf.order_N hd hd1 hz ho s w hw hs,hf.order_D hd hd1 hz ho s w hw hs⟩

theorem finiteFamily.even (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1)
    (hz : 0 < z) : Marks.EvenOrder ν := by
  intro w hw
  obtain ⟨Q,hQ⟩ := (Square.eventual_cover w.compact).exists
  refine ⟨Q,?_⟩
  filter_upwards [Outer.eventually Q] with R ho b k
  exact (hf.order_walls hd hd1 hz R b _ _ (fun _ => hw)).2.trans
    (hf.order_D hd hd1 hz ho _ _ (fun _ => hw)
      (fun _ y hy => image_eq_zero_of_notMem_tsupport (mt (@hQ y) hy)))

end Debye
