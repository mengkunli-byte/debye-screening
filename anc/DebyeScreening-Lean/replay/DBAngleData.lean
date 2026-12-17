import DBAngleInsert
import DBPhaseGrid

/-! Angular comparison data with the sole remaining pressure input isolated. -/
open Filter Topology MeasureTheory
noncomputable section
namespace Debye
open Marks
variable {d z C : ℝ} {ν : Family} {Z : Partitions} {k : ℕ}

def SingleGap (ν : Family) : Prop := ∀ w : Weight, Positive w →
  Tendsto (fun q => (∫ a, single w a ∂ν .D q) - ∫ a, single w a ∂ν .N q)
    Square.exhaust (𝓝 0)

theorem finiteFamily.insert (hf : finiteFamily d z ν Z) (hd : 0<d) (hd1 : d<1) (hz : 0<z)
    (s : Fin k → Bool) (w : Fin k → Weight) (hw : ∀ i,Positive (w i)) (v : Weight) (hv : Positive v) :
    ∃ r b : ℝ, 0<r ∧ ∀ᶠ q in Square.exhaust, Debye.Insert.Bound (ν .D q) (ν .N q)
      (obs s w) (single v) r b := by
  have hp : ∀ b q, IsProbabilityMeasure (ν b q) := hf.probability
  have hu := (hf.even hd hd1 hz).uniform hf hd hd1
  obtain ⟨A,hA⟩ := ExpMark.exp_pair (hu .D) w v zero_lt_one (by norm_num : (0:ℝ)<3)
  obtain ⟨B,hB⟩ := ExpMark.exp_pair (hu .N) w v zero_lt_one (by norm_num : (0:ℝ)<3)
  obtain ⟨K,hK⟩ := v.bdd
  have hk : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine ⟨z/(K+1),2*(A*B),by positivity,?_⟩
  filter_upwards [hA,hB,Square.eventual_cover v.compact] with Q ha hb hs
  have hI := Angular.insert_budget (μ:=ν .D Q) (ν:=ν .N Q) s w v ha.1 hb.1
  have H (t : ℝ) (ht : 0<t) (ht' : t<z/(K+1)) :=
    Angular.insert_nonneg s w v ((hf .D Q).hasExp hd hd1) ((hf .N Q).hasExp hd hd1) t
    (hf.insert_order hd hd1 Q s w hw hv (r:=t) (fun y _ => by
      have hb' := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hK y))
      exact (mul_le_mul_of_nonneg_left (hb'.trans (by linarith : K ≤ K+1)) ht.le).trans
        ((lt_div_iff₀ (by positivity : 0<K+1)).mp ht').le)
      (fun y hy => image_eq_zero_of_notMem_tsupport (mt (@hs y) hy)))
  exact ⟨hI.1,hI.2.trans (mul_le_mul_of_nonneg_left (mul_le_mul ha.2 hb.2
    (integral_nonneg fun _ => (Real.exp_pos _).le)
    ((integral_nonneg fun _ => (Real.exp_pos _).le).trans ha.2)) zero_le_two),
    fun t ht ht' => (H t ht ht').1,fun t ht ht' => (H t ht ht').2⟩

theorem finiteFamily.data (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1)
    (hz : 0 < z) (ho : SingleGap ν) : Marks.Data ν := by
  have hp : ∀ b q, IsProbabilityMeasure (ν b q) := hf.probability
  exact ⟨hf.order hd hd1 hz,ho,fun s w q b => ((hf b q).hasExp hd hd1).moment s w,
    fun s w hw q b => (hf.positive hd hd1 hz s w hw q b).2,hf.insert hd hd1 hz⟩

theorem finiteFamily.select (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1)
    (hz : 0 < z) (hc : 0 < C) (hχ : Grid.NeutralChi d z (Grid.renorm d) C)
    (ho : SingleGap ν) : ∃ μ : Law, IsProbabilityMeasure μ ∧ HasVertexExp μ ∧
      ∀ b, MixedLimit Square.exhaust (ν b) μ b ∧ Joint b (ν b) μ ∧ VertexMoments (ν b) μ :=
  hf.select_grid hd hd1 hz hc hχ (hf.data hd hd1 hz ho) (hf.even hd hd1 hz)

end Debye
