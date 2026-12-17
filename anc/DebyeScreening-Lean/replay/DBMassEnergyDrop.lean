import DBMassBudget

/-! The high-frequency field-energy drop, first with a one-point estimate,
then with a gain from finite favourable-shell pressure increments. -/
noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology
namespace Debye.Mass
open Grid RealBox
variable {n : ℕ} {d h s t a b D U L T η R X : ℝ}

lemma split_pair [NeZero n] (hd : 0 < d) (hh : 0 < h) (hs : 0 < s)
    (hst : s ≤ t) (ha : 0 ≤ a) (hb : a ≤ b)
    (hl : Quiet (box n d a s .N).law X) (hp : 0 ≤ X) (hw : Sized n d h U L) :
    let μ := (box n d a s .N).law
    let ν := (box n d b t .N).law
    (∫ x,V x ∂μ) - (∫ x,V x ∂ν) ≤
      2*(2*t*(n^2*U) + (trace μ d h s - trace ν d h t)) + 2*(h^2*X)*(n^2*U) := by
  have ht := hs.trans_le hst
  have hm := sq_of_box (box n d a s .N) (grounded _ _ _ _ _ hd hs.le (Or.inr hs))
  have hn := sq_of_box (box n d b t .N) (grounded _ _ _ _ _ hd ht.le (Or.inr ht))
  have ho := fun v => loss_order hd hs hst (a:=fun _ : Site n => a)
    (b:=fun _ => b) (fun _ => ha) (fun _ => hb) v square_ok
  apply (split_high hd hh hm hn ho hl hp).trans
  apply add_le_add _ (mul_le_mul_of_nonneg_left hw.trace (by positivity))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h1 := drop_integral hd hs hh a n
  have h2 := upper_integral hd ht hh (ha.trans hb) n
  have h3 := mul_le_mul_of_nonneg_left hw.trace (show 0 ≤ 2*t by positivity)
  linarith only [h1,h2,h3]

lemma rough_step [NeZero n] (hd : 0 < d) (hh : 0 < h) (hs : 0 < s)
    (hst : s ≤ t) (ha : 0 ≤ a) (hb : a ≤ b) (hb' : b ≤ 4*a)
    (hl : Quiet (box n d a s .N).law X) (hp : 0 ≤ X) (hw : Sized n d h U L)
    (hD : 0 ≤ D) (hc : Stamp n d a t D) :
    (∫ x,V x ∂(box n d a s .N).law) - (∫ x,V x ∂(box n d b t .N).law) ≤
      gross n t D h U X := by
  let ν := (box n d b t .N).law
  have ht := hs.trans_le hst
  have hi : IsProbabilityMeasure ν := prob _ (tuned_ground hd ht (fun _ => b : Heights n))
  have h1 : 0 ≤ rebate ν b d h := by
    rw [rebate_eq]
    exact sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  have h2 : tariff ν b d h ≤ n^2*U*(4*D) :=
    (tariff_rough hd ht ha (ha.trans hb) hb' hc hh).trans
      (mul_le_mul_of_nonneg_right hw.trace (by positivity))
  apply (split_pair hd hh hs hst ha hb hl hp hw).trans
  rw [gross,trace_ward hd ht b h n]
  linarith only [trace_dom hd hs ha h n, fair_order hst n d h, h1,h2]

lemma fine_step [NeZero n] (hd : 0 < d) (hh : 0 < h) (hs : 0 < s)
    (hst : s ≤ t) (ha : 0 ≤ a)
    (hl : Quiet (box n d a s .N).law X) (hp : 0 ≤ X) (hw : Sized n d h U L)
    (hD : 0 ≤ D) (hc : Stamp n d a t D)
    (hT : 0 < T) (ht' : T ≤ 1) (htd : T*L*D ≤ 1/2) (he : 0 < η) (he' : η ≤ T)
    (hR : spotTotal (box n d a t .N).law a - spotTotal (box n d a s .N).law a ≤ R) :
    (∫ x,V x ∂(box n d a s .N).law) - (∫ x,V x ∂(box n d a t .N).law) ≤
      sharp n t D h U L X η T R := by
  let μ := (box n d a s .N).law
  let ν := (box n d a t .N).law
  have ht := hs.trans_le hst
  have hu := hw.pos
  have hL : 0 ≤ L := by
    let i : Site n := (0,0)
    rw [←hw.mass i]
    exact sum_nonneg fun j _ => (hw.row hd hh i).1 j
  have h1 : tariff ν a d h - tariff μ a d h ≤ U * R :=
    (tariff_cost (μ:=μ) (ν:=ν) hw (a:=a) (fun i => spot_order hd hs hst ha
      (u:=fun _ : Site n => a) (fun _ => ha) le_rfl i)).trans
      (mul_le_mul_of_nonneg_left hR hu.le)
  have h2 : rebate μ a d h - rebate ν a d h ≤
      U*((1+D*η*L)*R+n^2*(8*D*(η/T)^2))/η := by
    apply (pulse_budget hw hd hh hs hst ha hD hc hT ht' htd he he').trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left hR (by positivity)) _) hu.le) he.le
  apply (split_pair hd hh hs hst ha le_rfl hl hp hw).trans
  rw [sharp,trace_ward hd ht a h n,trace_ward hd hs a h n]
  linarith only [fair_order hst n d h,h1,h2]

end Debye.Mass
