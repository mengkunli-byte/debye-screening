import DBSensorArray
import DBFreeLoss
open Finset MeasureTheory ProbabilityTheory
noncomputable section
namespace Debye.Sensor
open Grid

variable {J ι : Type} [Fintype J] [Fintype ι]
abbrev Cells (J ι : Type) := J → ι → ℝ
abbrev Controls (J : Type) := (J → ℝ) × (J → ℝ)

def circular (J : Type) [Fintype J] := Measure.pi (fun _ : J => angleLaw)
def feeds (J : Type) [Fintype J] := (circular J).prod (circular J)

instance circ_prob (J : Type) [Fintype J] : IsProbabilityMeasure (circular J) := by
  unfold circular; infer_instance
instance feeds_prob (J : Type) [Fintype J] : IsProbabilityMeasure (feeds J) := by
  unfold feeds; infer_instance

def extract (z : J → Space ι) : Cells J ι × Controls J :=
    (fun j => (z j).1.1,fun j => (z j).1.2,fun j => (z j).2)

variable {μ : J → Measure (ι → ℝ)} [∀ j, IsProbabilityMeasure (μ j)]

lemma extract_mp (μ : J → Measure (ι → ℝ)) [∀ j, IsProbabilityMeasure (μ j)] :
    MeasurePreserving extract (Measure.pi (fun j => base (μ j)))
      ((Measure.pi μ).prod (feeds J)) := by
  have p := measurePreserving_arrowProdEquivProdArrow _ _ J μ (fun _ => angleLaw)
  have q := measurePreserving_arrowProdEquivProdArrow _ _ J
    (fun j => (μ j).prod angleLaw) (fun _ => angleLaw)
  have r := (p.prod (MeasurePreserving.id (circular J))).comp q
  exact (measurePreserving_prodAssoc _ _ _).comp r

def reply (u : Controls J) := fun j => phase (u.2 j - u.1 j)

def feed (a : Cells J ι) (t : J → ℝ) (v : Cells J ι) :=
    Real.exp (∑ j, signal (a j) (v j) (t j))

def send (s : J → ℝ) (y : Cells J ι) : Cells J ι := fun j i => s j + y j i

def adjust (μ : J → Measure (ι → ℝ)) (a : Cells J ι) (D : ℝ) (θ : J → ℝ) :=
    ∏ j, density (attenuation (harmonic (μ j) (a j)) D) (θ j) / harmonic (μ j) (a j) 0

omit [∀ j, IsProbabilityMeasure (μ j)] in
lemma likelihood_mul (a : Cells J ι) (D : ℝ) (s : J → ℝ) (z : J → Space ι) :
    (∏ j, likelihood (μ j) (a j) D (s j) (z j)) =
     adjust μ a D (extract z).2.2 * feed a (extract z).2.1 (send s (extract z).1) := by
  simp only [adjust,feed,Real.exp_sum,←prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  have he : signal (a j) (send s (extract z).1 j) ((extract z).2.1 j) =
      signal (a j) (z j).1.1 (s j + (z j).1.2) := by
    simp only [signal,send,extract]
    exact sum_congr rfl fun i _ => by rw [add_comm (s j),add_assoc]
  rw [he,likelihood]
  simp only [extract]
  ring

variable {A : J → Order.CovOp ι} {a : Cells J ι} {D : ℝ}
    (g : ∀ j, Order.Centred (μ j) (A j))
    (h : ∀ j, Controlled (harmonic (μ j) (a j)) D)

include h
omit [∀ j, IsProbabilityMeasure (μ j)] in
lemma adj_meas : Measurable (adjust μ a D) := by
  refine Finset.measurable_prod _ ?_
  exact fun j _ => (((h j).continuous.measurable.comp (measurable_pi_apply j)).div_const _)

omit [∀ j, IsProbabilityMeasure (μ j)] in
lemma adj_pos (θ : J → ℝ) : 0 < adjust μ a D θ :=
  Finset.prod_pos fun j _ => div_pos
    ((by norm_num : (0:ℝ) < 1/3).trans_le ((h j).range _).1) ((h j).pos 0)

include g
theorem array_extended (s : J → ℝ) (f : (J → ℂ) → ENNReal) (hf : Measurable f) :
    (∫⁻ z : Cells J ι × Controls J,
      ENNReal.ofReal (adjust μ a D z.2.2) *
      ENNReal.ofReal (feed a z.2.1 (send s z.1)) * f (reply z.2)
         ∂(Measure.pi μ).prod (feeds J)) =
    ∫⁻ x, f (wrap x) ∂gaussPi D s := by
  have hm : Measurable (fun z : J → Space ι => ∏ j, likelihood (μ j) (a j) D (s j) (z j)) :=
    Finset.measurable_prod _ fun j _ => ((h j).lk_cont (s j)).measurable.comp (measurable_pi_apply j)
  have he := array_identity g h s
  rw [array_density h] at he
  have hc : Measurable (fun z : Cells J ι × Controls J =>
      ENNReal.ofReal (adjust μ a D z.2.2) *
      ENNReal.ofReal (feed a z.2.1 (send s z.1)) * f (reply z.2)) := by
    have hθ := adj_meas h
    unfold feed send signal reply phase
    fun_prop
  rw [← lintegral_map hf wrap_cont.measurable, ← he,
     lintegral_map (g:=scan) hf scan_cont.measurable,
     lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal (g:=fun z => f (scan z)) (hf.comp scan_cont.measurable),
     ← (extract_mp μ).lintegral_comp hc]
  apply lintegral_congr
  intro z
  rw [Pi.mul_apply,likelihood_mul,ENNReal.ofReal_mul (adj_pos h _).le]
  rfl

abbrev Payload (J ι : Type) := ℝ × Cells J ι

def priced (μ : J → Measure (ι → ℝ)) (a : Cells J ι) (D : ℝ)
    (f : ℝ → (J → ℂ) → ENNReal) (u : Controls J) (w : Payload J ι) :=
  ENNReal.ofReal (adjust μ a D u.2) * ENNReal.ofReal (feed a u.1 w.2) *
    f w.1 (reply u)

def charge (μ : J → Measure (ι → ℝ)) (a : Cells J ι) (D : ℝ)
    (f : ℝ → (J → ℂ) → ENNReal) (ρ : Measure (Payload J ι)) :=
  ∫⁻ u, ∫⁻ w, priced μ a D f u w ∂ρ ∂feeds J

def packet (T : (J → ℝ) → ℝ) (μ : J → Measure (ι → ℝ)) (p : Measure (J → ℝ)) :=
    (p.prod (Measure.pi μ)).map (fun z => (T z.1,send z.1 z.2))

omit g [∀ j, IsProbabilityMeasure (μ j)] in
lemma priced_meas {f : ℝ → (J → ℂ) → ENNReal} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (priced μ a D f)) := by
  have hθ := adj_meas h
  refine Measurable.mul ?_ (hf.comp (show Measurable
    (fun z : Controls J × Payload J ι => (z.2.1, reply z.1)) by
      unfold reply phase; fun_prop))
  unfold feed signal
  fun_prop

theorem packet_charge {f : ℝ → (J → ℂ) → ENNReal} (hf : Measurable (Function.uncurry f))
    {T : (J → ℝ) → ℝ} (ht : Measurable T)
    (p : Measure (J → ℝ)) [IsProbabilityMeasure p] :
    charge μ a D f (packet T μ p) =
      ∫⁻ s, ∫⁻ x, f (T s) (wrap x) ∂gaussPi D s ∂p := by
  have hr := priced_meas h hf
  have hs : Measurable (fun z : (J → ℝ) × Cells J ι => (T z.1,send z.1 z.2)) := by
    unfold send; fun_prop
  have hm : Measurable (fun w => ∫⁻ u, priced μ a D f u w ∂feeds J) :=
    hr.lintegral_prod_left
  rw [charge,packet,lintegral_lintegral_swap hr.aemeasurable,
    lintegral_map hm hs,lintegral_prod (fun z : (J → ℝ) × Cells J ι =>
      ∫⁻ u, priced μ a D f u (T z.1, send z.1 z.2) ∂feeds J) ((hm.comp hs).aemeasurable)]
  apply lintegral_congr
  intro s
  have hq : Measurable (f (T s)) := hf.comp (measurable_const.prodMk measurable_id)
  rw [← array_extended g h s _ hq,lintegral_prod]
  · rfl
  · have hθ := adj_meas h
    change AEMeasurable (fun z : Cells J ι × Controls J =>
      ENNReal.ofReal (adjust μ a D z.2.2) *
      ENNReal.ofReal (feed a z.2.1 (send s z.1)) * f (T s) (reply z.2)) _
    unfold feed send signal reply phase
    fun_prop

end Debye.Sensor

