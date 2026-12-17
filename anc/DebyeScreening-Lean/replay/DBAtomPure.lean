import DBAtomKernel
import DBOnUniform
import DBPole

/-! The doubled signed array gives a bound on the pure two-configuration
kernel at any exponent r covered by the row estimate. -/
open MeasureTheory Filter Topology Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Debye.Grid
open Onsager

variable {k n : ℕ}

private lemma neg_charge (s : Bool) : charge (!s) = -charge s := by
  cases s <;> simp [charge]

private lemma atom_join (μ : Measure (Heights n)) (o : Plane) (a d bK : ℝ)
    (s : Fin k → Bool) (x : (Fin k → Site n) × (Fin k → Site n)) :
    pureK μ (atomPhase a d bK s) x =
      (amplitude d bK a)^(k+k) • charArray μ
        (arraySource o a (Fin.elim0 : Fin 0 → ℝ) Fin.elim0
          (Fin.append s (fun i => !(s i))) (Fin.appendEquiv k k x)) := by
  rw [pureK,charArray,← integral_smul]
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  dsimp only
  rw [source_read,show Fin.appendEquiv k k x = Fin.append x.1 x.2 from rfl]
  simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,neg_charge,neg_mul,
    Finset.sum_neg_distrib,univ_eq_empty,sum_empty,zero_add,phase_add,atomPhase]
  have hn (u) : conj (phase u) = phase (-u) := by simp [phase,← Complex.exp_conj]
  simp only [pow_add,Complex.real_smul,map_mul,Complex.ofReal_mul,Complex.conj_ofReal,hn]
  ring

private theorem atom_bound {d bK r t a B A : ℝ} {μ : Measure (Heights n)}
    {o : Plane} (ha : 0 < a) (hA : 0 ≤ A) (hn : 0 < n)
    (hd : 0<d) (hp : 0<r) (hq : d*r ≤ t) (hq1 : t<1) (hB : 0≤B)
    (hv : ∀ i : Site n, a^2 ≤ A * siteMass i)
    (hb : BareMajorant μ o a d bK (walls t) (kernel t) B (d/t)) (s : Fin k → Bool) :
    ((a ^ 2)^k)^2 * ∑ z, ‖pureK μ (atomPhase a d bK s) z‖^r ≤
      (A^(k+k) * (B^(k+k))^r) * coeff ((rowCost t + 1)^(d/t*r)) (d/t*r) (k+k) := by
  have ht := (mul_pos hd hp).trans_le hq
  have h := mesh_rows ht.le hq1 hn
  have hw := h.plain_bound (I:=Fin (k+k))
    (show 0 ≤ d/t*r by positivity)
    (show d/t*r ≤ 1 by rw [div_mul_eq_mul_div]; exact (div_le_one ht).mpr hq)
  rw [Fintype.card_fin] at hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw
    (show 0 ≤ A^(k+k) * (B^(k+k))^r by positivity))
  rw [← (Fin.appendEquiv k k).sum_comp,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  let j := Fin.appendEquiv k k z
  have hj : ((a ^ 2)^k)^2 ≤ A^(k+k) * ∏ i,siteMass (j i) := by
    have hv' := prod_le_prod₀ (s:=univ) (f:=fun _ : Fin (k+k) => a^2)
      (g:=fun i => A*siteMass (j i)) (fun _ _ => sq_nonneg _) (fun i _ => hv _)
    simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul,Nat.mul_two,Nat.mul_add] using hv'
  have he : ‖pureK μ (atomPhase a d bK s) z‖^r ≤
      (B^(k+k))^r * majorant (walls t) (kernel t) j ^ (d/t*r) := by
    have hb' := hb (Fin.append s (fun i => !(s i))) j
    rw [atom_join μ o, norm_smul,Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ amplitude d bK a ^ (k+k) by unfold amplitude; positivity)]
    rw [Real.rpow_mul (majorant_nonneg h.Bge h.Knn j),← Real.mul_rpow (by positivity)
      (Real.rpow_nonneg (majorant_nonneg h.Bge h.Knn j) _)]
    exact Real.rpow_le_rpow (by unfold amplitude; positivity) hb' hp.le
  refine (mul_le_mul hj he (by positivity)
    (mul_nonneg (by positivity) (prod_nonneg (fun i _ => h.nn _)))).trans ?_
  unfold j
  exact le_of_eq (by ring)

theorem atom_pure {q : Square} {d bK r t : ℝ} {μ : ∀ N, Measure (Heights (order q N))}
    {B : ℝ} (hd : 0<d) (hp : 0<r) (hq : d*r≤t) (hq1 : t<1) (hB : 0≤B)
    (hb : ∀ᶠ N in atTop, BareMajorant (μ N) q.center (mesh N) d bK
      (walls t) (kernel t) B (d/t)) (s : Fin k → Bool) :
    ∃ C : ℝ, ∀ᶠ N in atTop, ((mesh N ^ 2)^k)^2 *
      ∑ z : ((Fin k → Row q N) × (Fin k → Row q N)),
        ‖pureK (μ N) (atomPhase (mesh N) d bK s) z‖^r ≤ C := by
  refine ⟨((2*q.radius+1)^2)^(k+k) * (B^(k+k))^r *
    coeff ((rowCost t + 1)^(d/t*r)) (d/t*r) (k+k),?_⟩
  filter_upwards [hb,eventually_gt_atTop (0:ℕ)] with N hN hn
  have ha : 0 < mesh N := by unfold mesh; positivity
  exact atom_bound ha (sq_nonneg _) (order_pos q N) hd hp hq hq1 hB
    (area_site ha.le (mesh_len q hn).2) hN s

end Debye.Grid
