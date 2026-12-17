import DBWaveAngles
open Finset MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace Debye.Grid
open Shell
variable {n m k L r : ℕ} {d σ:ℝ}

def residualCost (d σ:ℝ) (L:ℕ) :=
  400 * (↑(13*L:ℕ):ℝ)^2 * congestion (13*L) / stiffness d + σ * (4 * congestion (13*L))

lemma residualCost_nonneg (hd:0<d) (hσ:0≤σ) (L:ℕ) : 0 ≤ residualCost d σ L := by
  unfold residualCost congestion stiffness
  positivity

namespace Pavement
variable (W:Pavement m L n k)
def residualL (v:Heights n) : Sensor.Observable (Site n) :=
   ∑ j, v j • ((LinearMap.proj j : Sensor.Observable (Site n)) -
     (meanL m).comp (patchMap ((tile m false false).trans (W.T (W.rep j)))))

lemma residualL_apply (v x:Heights n) :
    W.residualL v x = ∑j, v j * (x j - W.centre (W.rep j) x) := by
  rw [residualL, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,smul_eq_mul,LinearMap.sub_apply,
    LinearMap.proj_apply,LinearMap.comp_apply,meanL_apply]
  rfl

lemma individual (hm:0<m) (hL:4*m≤L) (j:Site n) (x:Heights n) (C:ℝ)
    (h:∀i:Site n, shellIdx j i ≤ 13*L → (x j - x i)^2 ≤ C) :
    (x j - W.centre (W.rep j) x)^2 ≤ C := by
  let y (i:Site m) := x (W.T (W.rep j) (tile m false false i))
  change (x j - fullMean y)^2 ≤ _
  rw [←mean_diff hm y]
  apply le_of_mul_le_mul_left _ (show 0<(m:ℝ)^2 by positivity)
  refine (site_jensen hm _).trans ?_
  have hs (i:Site m) (_ : i ∈ univ) : (x j - y i)^2 ≤ C := by
    apply h
    apply (shell_tri _ (W.p (W.rep j)) _).trans
    have := W.close j
    have := W.near (W.rep j) (tile m false false i)
    omega
  simpa [sum_const, card_univ,site_card, sq] using sum_le_sum hs

lemma individual_sum (hm:0<m) (hL:4*m≤L) (j:Site n) (x:Heights n) (a:ℝ) :
    (x j - W.centre (W.rep j) x)^2 ≤
      4 * ∑ i ∈ univ.filter (fun i => shellIdx j i ≤ 2*(13*L)), (x i - a)^2 := by
  let s := univ.filter (fun i => shellIdx j i ≤ 2*(13*L))
  have hb (t:Site n) (ht:shellIdx j t ≤ 13*L) :
      (x t - a)^2 ≤ ∑ i ∈ s,(x i - a)^2 :=
    single_le_sum (f:=fun i => (x i-a)^2) (fun i _ => sq_nonneg _)
      (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  apply W.individual hm hL
  intro i hi
  nlinarith only [hb j (by simp [shellIdx,Nat.dist]),hb i hi,sq_nonneg (x i+x j-2*a)]

lemma diagonal (n r:ℕ) : Multiplicity (fun j:Site n => j) r (congestion r) := by
  simpa using regular_centres (n:=n) (k:=n) (m:=1) (fun j=>j) (by decide) (by simp) r

lemma residual_energy (hm:0<m) (hL:4*m≤L) (v x:Heights n) :
    W.residualL v x ^2 ≤ (400 * (↑(13*L:ℕ):ℝ)^2 * congestion (13*L) * ∑i,v i^2) * grad x := by
  rw [residualL_apply]
  apply (sum_mul_sq_le_sq_mul_sq univ v _).trans
  rw [show ∀a b c:ℝ, a*b*c = b*(a*c) by intros; ring]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
  have h (j:Site n) (_:j∈univ) : (x j-W.centre (W.rep j) x)^2 ≤
      400 * (↑(13*L:ℕ):ℝ)^2 * localE j (13*L) x := by
    refine (W.individual_sum hm hL j x (centreMean j (13*L) x)).trans ?_
    linarith only [loc_weight j (r:=13*L) (by omega) x]
  refine (sum_le_sum h).trans ?_
  rw [←mul_sum,mul_assoc (400*_)]
  exact mul_le_mul_of_nonneg_left ((diagonal n (13*L)).reuse x) (by positivity)

lemma residual_noise (hm:0<m) (hL:4*m≤L) (v x:Heights n) :
    W.residualL v x ^2 ≤ (4 * congestion (13*L) * ∑i,v i^2) * ∑i,x i^2 := by
  rw [residualL_apply]
  apply (sum_mul_sq_le_sq_mul_sq univ v _).trans
  rw [show ∀a b c:ℝ, a*b*c = b*(a*c) by intros; ring]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
  refine (sum_le_sum (fun j _ => W.individual_sum hm hL j x 0)).trans ?_
  simp only [sub_zero]
  rw [←mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((diagonal n (13*L)).widen (by omega) _ (fun _=> sq_nonneg _)) (by positivity)

theorem residual (hm:0<m) (hL:4*m≤L) (b:Site n) (hd:0<d) (hσ:0≤σ) (v:Heights n) :
   Integrable (fun x => (∑j, v j * (x j - W.centre (W.rep j) x))^2) (waveGaussian b hd σ) ∧
   (∫x,(∑j, v j * (x j - W.centre (W.rep j) x))^2 ∂waveGaussian b hd σ) ≤
     residualCost d σ L * ∑i,v i^2 := by
  have hμ := wave_gaussian b hd hσ
  let f := W.residualL v
  let g := f.toContinuousLinearMap
  have hi : MemLp g 2 (waveGaussian b hd σ) := g.comp_memLp' IsGaussian.memLp_two_id
  simp_rw [←residualL_apply]
  refine ⟨hi.integrable_sq, ?_⟩
  have hv := (wave_signal b hd hσ).var (wave_pos b hd hσ) g
  rw [variance_eq_integral g.continuous.aemeasurable,wave_zero b hd hσ g] at hv
  simp only [sub_zero] at hv
  change (∫ x, f x ^2 ∂waveGaussian b hd σ) = f (waveCov b hd σ f) at hv
  refine hv.le.trans ?_
  rw [wave_value,residualCost,add_mul, mul_assoc σ]
  have hs : 0<stiffness d := by unfold stiffness; positivity
  have hc : 0≤congestion (13*L) := sq_nonneg _
  refine add_le_add (dual_from_primal (anchored _ _ hd) _ _ (by positivity) ?_)
    (mul_le_mul_of_nonneg_left (dual_bases _ (by positivity) (W.residual_noise hm hL v)) hσ)
  intro x
  rw [anchor_base, mul_add]
  refine (W.residual_energy hm hL v x).trans (le_add_of_le_of_nonneg ?_ (by positivity))
  field_simp
  exact le_rfl

end Pavement
end Debye.Grid

#print axioms Debye.Grid.Pavement.residual
