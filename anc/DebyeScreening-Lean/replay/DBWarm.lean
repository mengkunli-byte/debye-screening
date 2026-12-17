import DBBulk

/-! Change from the principal zero-mode convention to a genuine tiny
positive mass *before* testing the sign path. The bounded integrand is
the probability over the same independent bond uniforms. -/
open MeasureTheory Finset Filter
open scoped Classical
noncomputable section
namespace Debye.Cross
open Grid RealBox

variable {m R s N : ℕ} {β z bK : ℝ}

def spanEvent (B : RealBox (Site m)) (o : Cell) (R : ℕ) (x : Cell) : Set (Mark (Site m)) :=
  {ω | ω.2 ⊆ B.bonds ∧ LocalLong o R x ω.2}

lemma span_meas (B : RealBox (Site m)) (o : Cell) (R : ℕ) (x : Cell) :
    MeasurableSet (spanEvent B o R x) :=
  (Set.to_countable {S | S ⊆ B.bonds ∧ LocalLong o R x S}).measurableSet.preimage measurable_snd

theorem span_eval (B : RealBox (Site m)) (h : B.Grounded) (o : Cell) (R : ℕ) (x : Cell) :
    B.marked.real (spanEvent B o R x) = ∫ v, raw B o R x v ∂B.law := by
  let E := spanEvent B o R x
  have hb (ω : Mark (Site m)) : |E.indicator (1 : Mark (Site m) → ℝ) ω| ≤ 1 := by
    simp only [Set.indicator_apply,Pi.one_apply]
    split <;> norm_num
  rw [← integral_indicator_one (span_meas B o R x)]
  rw [B.marked_integral h (measurable_one.indicator (span_meas B o R x)) hb]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  let J := bondWindow B o R x
  let a (S : Finset (Site m × Site m)) := if LocalLong o R x S then (1:ℝ) else 0
  have hj : Bond.eval (B.edgeProb v) B.bonds (fun S => a (S ∩ J)) =
      Bond.eval (B.edgeProb v) J a := by
    have hh := (Bond.factor (B.edgeProb v) B.bonds
      ({()} : Finset Unit) (fun _ => J) (fun _ => a)
      (fun _ _ => filter_subset _ _) (fun i _ j _ h => (h (Subsingleton.elim i j)).elim))
    simp only [prod_singleton] at hh
    apply Eq.trans _ hh
    apply congrArg (Bond.eval _ _)
    funext S
    apply congrArg a
    ext e
    simp only [mem_inter]
  apply Eq.trans _ hj
  refine sum_congr rfl fun S hS => ?_
  have he := mem_powerset.mp hS
  rw [edgeProb_mass]
  simp only [spanEvent,Set.indicator_apply,Set.mem_ofPred_eq,he,true_and,Pi.one_apply,a,J]
  rw [local_bondWindow B he]

def heat (s : ℕ) := Real.log (48*(s:ℝ))^6/(48*(s:ℝ))^2

def massive (β z bK : ℝ) (s N : ℕ) :=
  box (side (s*N)) β (act β z bK (mesh N)) (heat s*(mesh N)^2) .N

lemma heat_pos (hs : 0 < s) : 0 < heat s := by
  have h : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hv := Real.log_pos (show (1:ℝ) < 48*s by linarith)
  unfold heat
  positivity

lemma warm (hd : 0 < β) (hs : 0 < s) (hN : 0 < N) :
    (massive β z bK s N).Grounded := by
  have h : 0 < heat s*(mesh N)^2 := by
    have ht := heat_pos hs
    unfold mesh; positivity
  exact grounded _ _ _ _ _ hd h.le (Or.inr h)

/-- One-sided consequence of total variation. The mean used for the lift
is over the whole free box. No uniformity in its size at fixed mesh. -/
def WeakMass (β z bK : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s in (atTop : Filter ℕ), ∀ᶠ N in (atTop : Filter ℕ),
    ∀ f : Heights (side (s*N)) → ℝ, Measurable f → (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
      (∫ v, f (principalLift univ (Real.pi/4) v) ∂reference β z bK s N) ≤
        (∫ v, f v ∂(massive β z bK s N).law) + ε

def massiveCost (β z bK : ℝ) (s N : ℕ) :=
  (massive β z bK s N).marked.real
    (spanEvent (massive β z bK s N) (inner (s*N)) (s*N) (0,0))

def WarmMacro (β z bK : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ s in (atTop : Filter ℕ),
    ∀ᶠ N in (atTop : Filter ℕ), massiveCost β z bK s N ≤ ε

theorem WarmMacro.remove_mass (h : WarmMacro β z bK) (hd : 0 < β)
    (hw : WeakMass β z bK) : Macro β z bK := by
  intro ε hε
  have he : 0 < ε/2 := by positivity
  apply ((h _ he).and_eventually ((hw _ he).and (eventually_gt_atTop 0))).mono
  rintro s ⟨hs,hw',hs'⟩
  filter_upwards [hs,hw',eventually_gt_atTop 0] with N hN hwN hN'
  have hg : (massive β z bK s N).Grounded := warm hd hs' hN'
  have hl := hwN (raw _ (inner (s*N)) (s*N) (0,0)) (raw_meas _) (raw_bounds _ hg)
  rw [massiveCost,span_eval _ hg] at hN
  exact hl.trans (by linarith)

end Debye.Cross
