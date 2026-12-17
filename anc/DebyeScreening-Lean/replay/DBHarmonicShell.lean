import DBBlockGradient

/-! Interior evaluation on discrete harmonic subspaces.  Only the variational
definition of harmonicity is used. The mean reference b is arbitrary. -/
open Finset
noncomputable section
namespace Debye.Grid
open Shell
variable {n : ℕ}

def shellIdx (i j : Site n) : ℕ :=
  max (Nat.dist i.1.val j.1.val) (Nat.dist i.2.val j.2.val)

def pairing (x v : Heights n) := ∑ e ∈ bonds n, (x e.1-x e.2)*(v e.1-v e.2)

def LocalHarmonic (x : Heights n) (i : Site n) (R : ℕ) : Prop :=
  ∀ v : Heights n, (∀ j, R ≤ shellIdx i j → v j = 0) → pairing x v = 0

lemma gap_shell (i : Site n) (e : Site n × Site n) (he : e ∈ bonds n) :
    shellIdx i e.1 ≤ shellIdx i e.2 + 1 ∧ shellIdx i e.2 ≤ shellIdx i e.1 + 1 := by
  rw [mem_bonds,step] at he
  unfold shellIdx Nat.dist
  omega

lemma shell_has_exterior (i : Site n) {R : ℕ} (hR : 2*R ≤ n) :
    ∃ j, R ≤ shellIdx i j := by
  by_cases h : R ≤ i.1.val
  · refine ⟨(⟨0,by omega⟩,i.2), ?_⟩; simp only [shellIdx,Nat.dist]; omega
  · refine ⟨(⟨n-1,by omega⟩,i.2), ?_⟩; simp only [shellIdx,Nat.dist]; omega

lemma grad_zero_mean (x : Heights n) (i : Site n) (h : grad x ≤ 0) :
    x i = fullMean x := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.1.isLt
  have ht := (single_le_sum (f := fun j => (x j-fullMean x)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans (cell_poincare hn x)
  have hs := ht.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _)))

lemma clip_step (a b c : ℝ) :
    (max (a-c) 0 - max (b-c) 0)^2 ≤ (a-b)*(max (a-c) 0-max (b-c) 0) := by
  simp only [max_def]
  split_ifs <;> nlinarith

theorem LocalHarmonic.upper {x : Heights n} {i : Site n} {R k : ℕ}
    (h : LocalHarmonic x i R) (hR : 2*R ≤ n) (hk : k ≤ R)
    {c : ℝ} (hc : ∀ j, shellIdx i j = k → x j ≤ c) : x i ≤ c := by
  let v (j : Site n) := if shellIdx i j ≤ k then max (x j-c) 0 else 0
  have hz (j : Site n) (hj : k ≤ shellIdx i j) : v j = 0 := by
    unfold v
    split_ifs with h'
    · exact max_eq_right (sub_nonpos.mpr (hc _ (le_antisymm h' hj)))
    · rfl
  have hq := h v (fun j hj => hz j (hk.trans hj))
  have hb : grad v ≤ pairing x v := by
    refine sum_le_sum fun e he => ?_
    obtain ⟨h1,h2⟩ := gap_shell i e he
    by_cases hi : shellIdx i e.1 ≤ k ∧ shellIdx i e.2 ≤ k
    · simp only [diffCost,v,ite_true,hi.1,hi.2]
      exact clip_step _ _ _
    · simp [diffCost,hz _ (show k ≤ shellIdx i e.1 by omega),
        hz _ (show k ≤ shellIdx i e.2 by omega)]
  obtain ⟨p,hp⟩ := shell_has_exterior i hR
  have hv : v i = 0 := by
    rw [hq] at hb
    rw [grad_zero_mean v i hb,← grad_zero_mean v p hb,hz _ (hk.trans hp)]
  have ht : shellIdx i i = 0 := by simp [shellIdx,Nat.dist]
  simp only [v,ht,Nat.zero_le,ite_true] at hv
  exact sub_nonpos.mp ((le_max_left _ _).trans hv.le)

lemma LocalHarmonic.neg {x : Heights n} {i : Site n} {R : ℕ}
    (h : LocalHarmonic x i R) : LocalHarmonic (fun j => -x j) i R := by
  intro v hv
  unfold pairing
  simp only [show ∀ a b:ℝ, -a - -b = -(a-b) from fun a b => by ring,neg_mul, sum_neg_distrib]
  exact neg_eq_zero.mpr (h v hv)

theorem LocalHarmonic.maxsq {x : Heights n} {i : Site n} {R k : ℕ}
    (h : LocalHarmonic x i R) (hR : 2*R ≤ n) (hk : k ≤ R)
    {b M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ j, shellIdx i j = k → (x j-b)^2 ≤ M) :
    (x i-b)^2 ≤ M := by
  have hi : x i ≤ b + Real.sqrt M := h.upper hR hk (fun j hj => by
    linarith only [Real.le_sqrt_of_sq_le (hc j hj)])
  have hl : -x i ≤ -b + Real.sqrt M := h.neg.upper hR hk (fun j hj => by
    linarith only [Real.le_sqrt_of_sq_le (x:=b - x j) (y:=M) (by rw [sub_sq_comm]; exact hc j hj)])
  nlinarith only [hi, hl, Real.sq_sqrt hM]

end Debye.Grid

