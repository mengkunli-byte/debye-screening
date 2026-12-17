import DBOnTrial
open Real Finset
noncomputable section
namespace Debye.Shell
open Grid
variable {n R : ℕ}

def diffCost (v : Heights n) (e : Site n × Site n) := (v e.1 - v e.2)^2

def grad (v : Heights n) : ℝ := ∑ e ∈ bonds n, diffCost v e

lemma sum_of_single {α : Type*} {s : Finset α} (f : α → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (he : ∀ i ∈ s, ∀ j ∈ s, i = j) (hf : ∀ i ∈ s, f i ≤ A) :
    (∑ i ∈ s, f i) ≤ A := by
  rcases s.eq_empty_or_nonempty with hs|hs
  · rwa [hs,sum_empty]
  · have ht := card_le_one.mpr he
    have := card_pos.mpr hs
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
    rw [sum_singleton]
    exact hf _ (mem_singleton_self _)

def alongX (e : Site n × Site n) := e.1.1.val+1=e.2.1.val ∧ e.1.2.val=e.2.2.val

instance (e : Site n × Site n) : Decidable (alongX e) := by unfold alongX; infer_instance

lemma right_cost (hR : 0 < R) (x y : Site n) :
    ∑ e ∈ ((bonds n).filter (fun e => e.1=y)).filter alongX,
      diffCost (trial R x) e ≤ costAt R x y (xgap x y) := by
  apply sum_of_single _ (costAt_nn _ _ _ _)
  · intro e he f hf
    simp only [mem_filter,alongX] at he hf
    have hl := he.1.2.trans hf.1.2.symm
    have h1 := congrArg (fun a : Site n => a.1.val) hl
    have h2 := congrArg (fun a : Site n => a.2.val) hl
    exact Prod.ext hl (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · intro e he
    simp only [mem_filter] at he
    rw [← he.1.2]
    exact horizontal hR _ _ _ he.2

lemma upward {e : Site n × Site n}
    (h : e ∈ bonds n ∧ ¬alongX e) :
    e.1.1.val=e.2.1.val ∧ e.1.2.val+1=e.2.2.val :=
  ((mem_bonds _).mp h.1).resolve_left h.2

lemma up_cost (hR : 0 < R) (x y : Site n) :
    ∑ e ∈ ((bonds n).filter (fun e => e.1=y)).filter (fun e => ¬alongX e),
      diffCost (trial R x) e ≤ costAt R x y (ygap x y) := by
  apply sum_of_single _ (costAt_nn _ _ _ _)
  · intro e he f hf
    simp only [mem_filter] at he hf
    have hl := he.1.2.trans hf.1.2.symm
    have h1 := congrArg (fun a : Site n => a.1.val) hl
    have h2 := congrArg (fun a : Site n => a.2.val) hl
    have he' := upward ⟨he.1.1,he.2⟩
    have hf' := upward ⟨hf.1.1,hf.2⟩
    exact Prod.ext hl (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · intro e he
    simp only [mem_filter] at he
    rw [← he.1.2]
    exact vertical hR _ _ _ (upward ⟨he.1.1,he.2⟩)

theorem energy_estimate (hR : 0 < R) (x : Site n) :
    grad (trial R x) ≤ 2*π*log R + 7000 := by
  have ho (e : Site n × Site n) (_ : e ∈ bonds n) : e.1 ∈ univ := mem_univ _
  rw [grad,← sum_fiberwise_of_maps_to ho]
  apply le_trans _ (cube_price hR x)
  apply sum_le_sum
  intro y _
  rw [← sum_filter_add_sum_filter_not _ alongX]
  exact (add_le_add (right_cost hR x y) (up_cost hR x y)).trans (pair_price R x y)
end Debye.Shell
