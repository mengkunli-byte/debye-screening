import DBRatioSite
import DBWarm
open Filter Topology
noncomputable section
namespace Debye.Cross
open Grid
variable {d z bK : ℝ} {N:ℕ}

theorem config (hd:0<d) (hd1:d<1) (hz:0<z) (hN:0<N) :
    Slits.Config N d bK 1 z 0 (act d z bK (mesh N)) := by
  refine ⟨hd,hd1,hN,le_rfl,by simp,by unfold act mesh amplitude; positivity,hz.le,?_⟩
  rw [act,mesh]
  field_simp
  exact le_rfl

lemma heat_small : ∀ᶠ r in (atTop:Filter ℕ),heat (4*r) ≤ 1 := by
  have hl : Tendsto (fun r:ℕ=>48*(↑(4*r:ℕ):ℝ)) atTop atTop := by
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<4)).const_mul_atTop (by norm_num)
  have ht := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp hl).pow 2
  simp only [Function.comp_def,one_mul,add_zero,div_pow,←pow_mul,
    zero_pow (by decide : (2:ℕ)≠0)] at ht
  exact ht.eventually (ge_mem_nhds zero_lt_one)

theorem config_warm (hd:0<d) (hd1:d<1) (hz:0<z) (bK:ℝ) :
    ∀ᶠ r in (atTop:Filter ℕ), ∀ (N:ℕ),0<N→
      Slits.Config N d bK 1 z (heat (4*r)*(mesh N)^2) (act d z bK (mesh N)) := by
  filter_upwards [heat_small,eventually_gt_atTop 0] with r h hr
  intro N hN
  have hu := config (bK:=bK) hd hd1 hz hN
  refine ⟨hd,hd1,hN,mul_nonneg (heat_pos (by omega)).le (sq_nonneg _),?_,
      hu.act,hu.strength,hu.act_cap⟩
  rw [mesh]
  field_simp
  exact h

end Debye.Cross

#print axioms Debye.Cross.config_warm
