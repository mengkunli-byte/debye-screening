import DBWindCapacity
import DBWindLocate
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Cross
open Grid Pins Pins.Reindex
variable {m n R N d : ℕ} {β A r K : ℝ} {C : RealBox (Site d)}
    {T H O V J : Finset (Site m)} {f : Heights d → ℝ} {x : Cell}

open Shell
variable {κ : Type} [Fintype κ] {Q : Quilt (Site d) κ}
  {e : κ → Site m ↪ Site d} {o : ℕ}

theorem islands_grad (hm : ∀ i,Match (e i) C (box m β A 0 .N))
    (hd : ∀ i,Q.D i = univ.map (e i)) (hc : C.bonds = bonds d)
    (x : Heights d) : ∑ i,grad (x ∘ e i) ≤ grad x := by
  let G := fun i => (bonds m).map (edges (e i))
  have hh (i) : grad (x ∘ e i) = ∑ a ∈ G i,diffCost x a := by
    unfold G
    rw [grad,sum_map]
    rfl
  have hl {i a} (ha : a ∈ G i) : a.1 ∈ Q.D i ∧ a ∈ bonds d := by
    obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
    rw [hd,←hc]
    exact ⟨mem_map_of_mem _ (mem_univ _),(hm i).bond hb⟩
  have hp : (↑(univ : Finset κ) : Set κ).PairwiseDisjoint G := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj => hij (Q.uniq (hl hi).1 (hl hj).1)
  simp_rw [hh]
  rw [←sum_biUnion hp,grad]
  apply sum_le_sum_of_subset_of_nonneg _ fun _ _ _ => sq_nonneg _
  intro a ha
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
  exact (hl hi).2

def escape (β : ℝ) := stiffness β * (2*Real.pi)^2 / 98

lemma escape_pos (hd : 0 < β) : 0 < escape β := by unfold escape stiffness; positivity

variable {fns : κ → Site (side R) ↪ Site d}

theorem islands_gap (hm : ∀ i,Match (fns i) C (box (side R) β A 0 .N))
    (hd : ∀ i,Q.D i = univ.map (fns i)) (ht : ∀ i,Q.T i = (pad R).map (fns i))
    (hC : C.Grounded) (hc : C.bonds = bonds d) (hk : C.K = stiffness β)
    (hR : 0 < R) (ho : 4*R < o) (ho' : o ≤ 16*R)
    (hx : Disjoint (unionMap fns (ringFence R o)) Q.S) :
    Q.wind.Gap C (unionMap fns (ringFence R o) ∪ Q.S)ᶜ (escape β) := by
  intro k u
  let x := Q.wind.offset k + put (unionMap fns (ringFence R o) ∪ Q.S)ᶜ u
  have hcap (i : κ) (_: i∈univ) :
      (2*Real.pi*(k i:ℝ))^2 ≤ 49*grad (x ∘ fns i) := by
    apply pad_capacity hR ho ho'
    · intro j hj
      have ht' : fns i j ∈ Q.T i := by rw [ht];exact mem_map_of_mem _ hj
      have hb := Q.mem ht'
      change Q.wind.offset k (fns i j) + put _ u (fns i j) = _
      rw [Q.offset k ht',put_not u (by simp [hb]),add_zero]
    intro j hj
    have ht' : fns i j ∈ unionMap fns (ringFence R o) :=
      mem_biUnion.mpr ⟨i,mem_univ _,mem_map_of_mem _ hj⟩
    have hb : fns i j ∉ Q.S := disjoint_left.mp hx ht'
    change Q.wind.offset k (fns i j) + put _ u (fns i j) = _
    rw [put_not u (by simp [ht']),add_zero]
    exact Q.wind.supp _ _ hb
  have hn : 0 ≤ ∑ i,C.mass i * (x i)^2 := sum_nonneg fun i _ =>
    mul_nonneg (hC.2.1 _) (sq_nonneg _)
  have he := sum_le_sum hcap
  simp only [mul_pow,← mul_sum] at he
  have h₁ := he.trans (mul_le_mul_of_nonneg_left (islands_grad hm hd hc x)
    (by norm_num))
  have h₂ : C.q x = (∑ i,C.mass i * (x i)^2) + stiffness β * grad x := by
    rw [RealBox.q,hc,hk,grad,mul_sum];rfl
  change _ ≤ C.q x
  rw [h₂]
  unfold escape
  linarith only [hn,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ stiffness β from hk ▸ hC.1.le)]

end Debye.Cross
