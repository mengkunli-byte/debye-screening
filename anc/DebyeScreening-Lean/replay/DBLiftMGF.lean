import DBLiftRisk

/-! From a one-edge exponential bound to a simultaneous load bound. -/
noncomputable section
open Finset MeasureTheory ProbabilityTheory Filter
namespace Debye.Lift
open Grid Shell Cross
variable {k n m : ℕ} {b : Site n} {a σ : ℝ} {hd : 0 < a}
variable {d : Heights n → Data k} {p : Site k → Site n}

def selected (k : ℕ) (C : Finset Cell) := (bonds k).filter fun e => base e ∈ C

lemma selected_bond {C : Finset Cell} (e : selected k C) : e.val ∈ bonds k :=
  (mem_filter.mp e.property).1

private lemma two (C : Finset Cell) (E : Finset (selected k C)) (V : Finset Cell)
    (h : ∀ e ∈ E, base e.val ∈ V) : E.card ≤ 2*V.card := by
  let idx (e : Edge k) := e.2.1.val - e.1.1.val
  rw [←card_range 2,←card_product]
  refine card_le_card_of_injOn (fun e => (idx e.val,base e.val)) ?_ ?_
  · intro e he
    have hs := (mem_bonds _).mp (selected_bond e)
    apply mem_product.mpr
    refine ⟨mem_range.mpr ?_,h e he⟩
    unfold step at hs
    simp only [idx]
    omega
  · intro e _ e' _ he
    have h₁ := (mem_bonds _).mp (selected_bond e)
    have h₂ := (mem_bonds _).mp (selected_bond e')
    simp only [idx,base,cell,Prod.mk.injEq] at he
    unfold step at h₁ h₂
    apply Subtype.ext
    simp only [Prod.ext_iff,Fin.ext_iff]
    omega

private lemma edge_M (C : Finset Cell)
    (hp : ∀ l : ℕ, 0 < l → Multiplicity p (m*l) (congestion l)) :
    Multiplicity (fun e : selected k C => p e.val.1) (4*m) (2*congestion 4) := by
  intro y
  let S := univ.filter (fun i => shellIdx (p i) y ≤ 4*(m*4))
  let E := (univ : Finset (selected k C)).filter
    fun e => shellIdx (p e.val.1) y ≤ 4*(4*m)
  have h := two C E (S.image cell) (fun e he => mem_image.mpr
    ⟨e.val.1, mem_filter.mpr ⟨mem_univ _,by rw [mul_comm m 4]; exact (mem_filter.mp he).2⟩,rfl⟩)
  have h' : E.card ≤ 2*S.card := h.trans (Nat.mul_le_mul_left _ card_image_le)
  exact le_trans (by exact_mod_cast h') (mul_le_mul_of_nonneg_left (hp 4 (by decide) y)
    (by norm_num : (0:ℝ) ≤ 2))

theorem witness_of_edge (hσ : 0 ≤ σ) (hm : 0 < m)
    (hp : ∀ l : ℕ, 0 < l → Multiplicity p (m*l) (congestion l))
    (hd' : Measurable d)
    (hl : ∀ e ∈ bonds k, InPatch (p e.1) (4*m) (fun x => (d x e:ℝ)))
    (he : ∀ e ∈ bonds k,
      (∫⁻ x, ENNReal.ofReal (Real.exp ((2*402*congestion 4*300000)*(d x e).natAbs))
        ∂waveGaussian b hd σ) ≤ ENNReal.ofReal 2) :
    WitnessMoment (waveGaussian b hd σ) d 300000 := by
  intro C
  let F (e : selected k C) (x : Heights n) := 300000*((d x e.val).natAbs:ℝ)
  have hf (e) : Measurable (F e) := (measurable_of_countable
      (fun y : Data k => 300000*((y e.val).natAbs:ℝ))).comp hd'
  have hp' (e : selected k C) : InPatch (p e.val.1) (4*m) (F e) := by
    intro x y c hx
    have hu : d x e.val = d y e.val := Int.cast_injective (α:=ℝ)
      (hl e.val (selected_bond e) x y c hx)
    unfold F
    rw [hu]
  have hv := (edge_M C hp).exponential (by norm_num [congestion]) (by positivity)
    b hd hσ hp' hf (fun _ => 1)
  have ht (e : selected k C) :
      (∫⁻ x, ENNReal.ofReal (Real.exp (402 * (2*congestion 4) * F e x))
        ∂waveGaussian b hd σ) ≤ ENNReal.ofReal (Real.exp 1) := by
    simp only [F,show ∀ u : ℝ, 402 * (2*congestion 4) * (300000*u) =
      2*402*congestion 4*300000*u from fun _ => by ring]
    exact (he _ (selected_bond e)).trans (ENNReal.ofReal_le_ofReal (by
      linarith [Real.add_one_le_exp 1]))
  have hu (x : Heights n) : (300000:ℝ)*load (d x) C = ∑ e, F e x := by
    unfold load F
    rw [Nat.cast_sum,mul_sum]
    exact sum_subtype (selected k C) (fun _ => Iff.rfl) _
  simp_rw [hu]
  apply (hv ht).trans
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one]
  have hh := two C (univ : Finset (selected k C)) C
    (fun e _ => (mem_filter.mp e.property).2)
  rw [card_univ,Fintype.card_coe] at hh
  have hq : ((selected k C).card:ℝ) ≤ 2*C.card := by exact_mod_cast hh
  norm_num [congestion]
  linarith [Nat.cast_nonneg (α:=ℝ) C.card]

end Debye.Lift
#print axioms Debye.Lift.witness_of_edge
