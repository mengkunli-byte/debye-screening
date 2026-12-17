import DBPoincare

/-! All box tests and all strictly interior circle readings have Riesz
representers, including joint measurability in the spatial parameter. -/
open MeasureTheory Filter Topology Set
noncomputable section
namespace Debye.Energy
variable {b : Wall} {q : Square} {d : ℝ}

lemma eval_bound (b : Wall) (q : Square) (p : Probe) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Trial b q, (eval b q p u)^2 ≤
      C * ∫ y in q.inside, total u.1 y := by
  cases p with
  | test f =>
    have h : 0 ≤ ∫ x in q.inside, (f.1 x)^2 := integral_nonneg fun _ => sq_nonneg _
    refine ⟨(∫ x in q.inside, (f.1 x)^2) * (2*(edge q)^2),by positivity,fun u => ?_⟩
    rw [mul_assoc]
    exact (cs (test_lp q.inside f) (center_lp q b u.1)).trans
      (mul_le_mul_of_nonneg_left (poincare q u) h)
  | circle x a =>
    by_cases h : 0 < a ∧ x ∈ q.core a
    · obtain ⟨C,hC,he⟩ := Radial.mean_bound h.1 h.2
      have hk : 0 < stiffness 1 := by unfold stiffness; positivity
      refine ⟨C * (2*(edge q)^2 + stiffness 1), by positivity, fun u => ?_⟩
      rw [mul_assoc,add_mul]
      simp only [eval,Probe.read,h,center_eq]
      change (Radial.mean x a (fun y => u.1.1 y-offset b q u.1))^2 ≤ _
      rw [Radial.avg_sub x h.1.le u.1.2.1.continuous continuous_const, Radial.avg_const]
      refine (he u.1 (offset b q u.1)).trans ?_
      apply mul_le_mul_of_nonneg_left _ hC.le
      have hp := poincare q u
      rw [center_eq] at hp
      exact add_le_add hp le_rfl
    · exact ⟨0,le_rfl,fun u => by simp [eval,Probe.read,h]⟩

theorem represent (b : Wall) (q : Square) (hd : 0 < d) (p : Probe) :
    ∃ v, Variation.Represents (vec b q d) (eval b q p) v := by
  apply Variation.represent
  · exact fun u v r s => ⟨comb u v r s,comb_vec _ _ _ _ _,comb_eval _ _ _ _ _⟩
  obtain ⟨C,hC,he⟩ := eval_bound b q p
  have hk : 0 < stiffness d := by unfold stiffness; positivity
  refine Variation.bounded (show 0 ≤ C/stiffness d by positivity) ?_
  intro u
  rw [vec,vector_norm hd]
  change _ ≤ C / stiffness d * (stiffness d * ∫ y in energyRegion b q, total u.1 y)
  rw [← mul_assoc, div_mul_cancel₀ _ hk.ne']
  have hs : q.inside ⊆ energyRegion b q := by
    unfold energyRegion
    split <;> simp
  exact (he u).trans <| mul_le_mul_of_nonneg_left (setIntegral_mono_set
    (total_int _ _) (ae_of_all _ <| total_pos _) hs.eventuallyLE) hC

variable {v : Probe → H (energyRegion b q)}

lemma read_vector_meas [MeasurableSpace (H (energyRegion b q))]
    [BorelSpace (H (energyRegion b q))]
    (hv : ∀ p, Variation.Represents (vec b q d) (eval b q p) (v p)) (a : ℝ) :
    Measurable (fun x : Plane => v (.circle x a)) := by
  have := second (energyRegion b q)
  exact Variation.measurable
    (fun x => hv (.circle x a)) (fun u => read_meas _ _ (center_cont ..))

lemma read_lub (hd : 0 < d) (hv : ∀ p, Variation.Represents (vec b q d) (eval b q p) (v p))
    {n : ℕ} (p : Fin n → Probe) (a : Fin n → ℝ) :
    IsLUB (gaussianEnergySet b q d p a) (‖∑ i,a i • v (p i)‖^2) := by
  have hl := (Variation.Represents.combination (fun i => hv (p i)) a
    (fun s t r c => ⟨comb s t r c,comb_vec _ _ _ _ _⟩)).lub
  convert hl using 1
  ext x
  simp only [gaussianEnergySet,mem_ofPred_eq,Set.mem_range,Variation.score,vec,
    vector_norm hd,eval,Trial,Subtype.exists]
  aesop

end Debye.Energy
