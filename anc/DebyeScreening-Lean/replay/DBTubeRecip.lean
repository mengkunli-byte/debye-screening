import DBTubeBlock
/-! Two-sided cosine partition bound, independent of exterior area,
with no factorization of the Gaussian law across tiles. -/
open MeasureTheory Finset Real
open scoped Classical
noncomputable section
namespace Debye.Tube
open Grid RealBox

variable {ι : Type} [Fintype ι] {B : RealBox ι} {I : ι → Prop}
  {N : ℕ} {d q bK z : ℝ}

def casing (B : RealBox ι) (I : ι → Prop) : ℝ :=
  ∑ i : {j // ¬ I j}, B.activity i.val

def signal (e : (Fin 13 × Site N) ≃ Subtype I) (d bK z : ℝ) (u : InPatch I) : ℝ :=
  ∑ j,pulse (fun i => e (j,i)) d bK z u

lemma signal_eq (e : (Fin 13 × Site N) ≃ Subtype I)
    (hA : ∀ i,B.activity i = act d z bK (mesh N)) (u : InPatch I) :
    B.phaseSum (join I u 0) = casing B I + signal e d bK z u := by
  rw [phaseSum,← Fintype.sum_subtype_add_sum_subtype I,add_comm]
  congr 1
  · apply sum_congr rfl
    intro i _
    simp only [join_at,i.property,↓reduceDIte,Pi.zero_apply,Real.cos_zero,mul_one]
  rw [←e.sum_comp,Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
    rw [hA,show join I u 0 (e (j,i)).val = u (e (j,i)) from fill_at I u _]

lemma ratio (h : B.Grounded) {S : InPatch I → ℝ} {c : ℝ}
    (he : ∀u,B.phaseSum (join I u 0) = c + S u) :
    B.wallZ I = B.emptyAct.wallZ I * Real.exp c * ∫ u,Real.exp (S u) ∂law B I := by
  have hu (u : InPatch I) : B.slice I 0 u =
      Real.exp c * (B.emptyAct.slice I 0 u * Real.exp (S u)) := by
    rw [zero_density,←Real.exp_add,←Real.exp_add,RealBox.slice,RealBox.weight,he]
    change Real.exp (_ - B.q (join I u 0) / 2) = _
    rw [show fill I u = join I u 0 from rfl]
    congr 1
    ring
  have hj := (B.emptyAct.wallZ_gt I h).ne'
  rw [law,B.emptyAct.pinned_eval,wallZ]
  simp_rw [hu]
  rw [integral_const_mul]
  unfold wallZ at hj ⊢
  field_simp

def pay (d bK q z : ℝ) := 13*|tileBound d bK q z|+1

lemma pay_pos (d bK q z : ℝ) : 0 < pay d bK q z := by unfold pay;positivity

omit [Fintype ι] in
lemma sum_bound (e : (Fin 13 × Site N) ≃ Subtype I) (u : InPatch I)
    (r : ℝ) (hr : r ≤ |signal e d bK z u|) :
    Real.exp r ≤ ∑ j,Real.exp (13*|pulse (fun i => e (j,i)) d bK z u|) := by
  let f (j : Fin 13) := pulse (fun i => e (j,i)) d bK z u
  obtain ⟨j,hj,hj'⟩ := exists_max_image univ (fun i => |f i|) univ_nonempty
  apply le_trans _ (single_le_sum (f:=fun i=> Real.exp (13*|f i|))
    (fun _ _ => (exp_pos _).le) hj)
  apply Real.exp_le_exp.mpr
  apply (hr.trans (abs_sum_le_sum_abs f univ)).trans
  simpa [nsmul_eq_mul] using sum_le_sum hj'

theorem reciprocal (e : (Fin 13 × Site N) ≃ Subtype I) (h : B.Grounded)
    (hA : ∀ i,B.activity i = act d z bK (mesh N))
    (hf : ∀j,Fits B I d (fun i=>e (j,i))) (hd : 0 < d) (hdq : d < q)
    (hq : q < 1) (hn : 0 < N) :
    B.Reciprocal I ((pay d bK q z)^2) := by
  have ht := fun j => tile_exp h (hf j) hd hdq hq hn bK z
  let g (j : Fin 13) (u : InPatch I) := Real.exp (13*|pulse (fun i => e (j,i)) d bK z u|)
  have hg (j) (_ : j ∈ univ) : Integrable (g j) (law B I) := (ht j).1
  have hsum : (∫ u,∑ j,g j u ∂law B I) ≤ pay d bK q z := by
    rw [integral_finsetSum _ hg]
    apply le_trans (sum_le_sum (s:=univ) (fun j _ => (ht j).2))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,pay]
    linarith only [le_abs_self (tileBound d bK q z)]
  have hpos : B.wallZ I = B.emptyAct.wallZ I * exp (casing B I) *
      (∫ u,exp (signal e d bK z u) ∂law B I) :=
    ratio h (signal_eq e hA)
  have hneg : B.negAct.wallZ I = B.emptyAct.wallZ I * exp (-(casing B I)) *
      (∫ u,exp (-(signal e d bK z u)) ∂law B I) := by
    apply ratio (B:=B.negAct) (S:=fun u => -(signal e d bK z u)) h
    intro u
    rw [←neg_add,←signal_eq e hA]
    simp [phaseSum,negAct]
  have bound (S : InPatch I → ℝ) (hs : Continuous S)
      (hr : ∀ u, S u ≤ |signal e d bK z u|) :
      (∫ u,exp (S u) ∂law B I) ≤ pay d bK q z := by
    have he := integrable_finsetSum _ hg
    have hc : Integrable (fun u => exp (S u)) (law B I) := he.mono'
      hs.rexp.aestronglyMeasurable (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
        exact sum_bound e u _ (hr u))
    exact (integral_mono hc he (fun u => sum_bound e u _ (hr u))).trans hsum
  have hc : Continuous (signal e d bK z) := by
    unfold signal pulse;fun_prop
  have hi := (B.emptyAct.wallZ_gt I h).le
  unfold Reciprocal
  apply le_trans (mul_le_mul (hpos.le.trans (mul_le_mul_of_nonneg_left
    (bound _ hc (fun u=>le_abs_self _)) (by positivity)))
    (hneg.le.trans (mul_le_mul_of_nonneg_left
      (bound _ hc.neg (fun u=>neg_le_abs _)) (by positivity)))
    (B.negAct.wallZ_gt I h).le (by have:=pay_pos d bK q z;positivity))
  rw [exp_neg]
  have := (exp_pos (casing B I)).ne'
  apply le_of_eq
  field_simp
end Debye.Tube
