import DBSubStrip
import DBRatioSubMean

open Finset MeasureTheory
noncomputable section
namespace Debye.Pins
open Grid Grid.Poisson

namespace StripFlow
variable {n : ℕ} {I : Finset (Site n)} (he : ∀ i ∈ I,groundedEnds i = 0)
    {a W K : ℝ}

lemma flow_bound (hw : ∀ i ∈ I, |(i.1.val:ℝ) - a| ≤ W)
    {e : Site n × Site n} (h : e ∈ path he) : |flow a e| ≤ 2*W+1 := by
  rcases mem_union.mp h with h|h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    have hi := abs_le.mp (hw _ i.property)
    simp only [flow,pos]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  have hi := abs_le.mp (hw _ i.property)
  simp only [flow,neg,Nat.cast_sub (limits i he).1,Nat.cast_one]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

include he in
lemma price (hk : 0 < K) (hw : ∀ i ∈ I, |(i.1.val:ℝ) - a| ≤ W)
    (v : Heights n) (hv : ∀ i ∉ I,v i = 0) :
    2*(∑ i ∈ I,v i) ≤ (∑ e ∈ bonds n,K*(v e.1-v e.2)^2) +
      (2*I.card:ℝ)*((2*W+1)^2/(4*K)) := by
  have hu (e) (h : e ∈ path he) :
      flow a e * (v e.1 - v e.2) ≤ K*(v e.1-v e.2)^2+(2*W+1)^2/(4*K) := by
    have hm := pow_le_pow_left₀ (abs_nonneg _) (flow_bound he hw h) 2
    rw [sq_abs] at hm
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith only [hm,sq_nonneg (flow a e-2*K*(v e.1-v e.2))]
  rw [←divergence he a v hv]
  apply (sum_le_sum hu).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg (path_sub he)
    (fun _ _ _ => by positivity))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast path_size he) (by positivity))

end StripFlow

variable {n : ℕ} {I H : Finset (Site n)} {d A t : ℝ} {b : Wall} {a W : ℝ}

def stripPrice (d W : ℝ) (k : ℕ) := (2*k:ℝ)*((2*W+1)^2/(4*stiffness d)) + k/2

lemma dummy_price (H : Finset (Site n)) (v : Heights n) :
    2*(∑ i ∈ I,v i) ≤ 2*(∑ i ∈ I,wipe H v i)+2*(∑ i ∈ H,v i^2)+(I.card:ℝ)/2 := by
  have hi (i) (_ : i ∈ I) :
      2*v i ≤ 2*wipe H v i + 2*(if i ∈ H then v i^2 else 0)+(1/2:ℝ) := by
    by_cases hh : i ∈ H
    · simp only [wipe,hh,↓reduceIte]
      linarith only [sq_nonneg (v i - 1/2)]
    simp [wipe,hh]
  have he := sum_le_sum hi
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,←sum_filter,
    sum_const,nsmul_eq_mul] at he
  have hl : (∑ i ∈ I.filter (· ∈ H),v i ^ 2) ≤ ∑ i ∈ H,v i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (fun i h => (mem_filter.mp h).2) (fun _ _ _ => sq_nonneg _)
  linarith only [he,hl]

lemma strip_bound (hk : 0 < stiffness d) (ht : 0 ≤ t) (H : Finset (Site n))
    (he : ∀ i ∈ I,groundedEnds i = 0) (hw : ∀ i ∈ I, |(i.1.val:ℝ) - a| ≤ W)
    (v : Heights n) (hv : ∀ i ∉ I,v i = 0) :
    2*(∑ i ∈ I,v i) - (ground (box n d A t b) H).q v ≤ stripPrice d W I.card := by
  have hp := StripFlow.price he hk hw (wipe H v) (by intro i h; simp [wipe,hv i h])
  have hq : 0 ≤ ∑ i,(box n d A t b).mass i * (wipe H v i)^2 := by
    apply sum_nonneg
    intro i _
    simp only [box]
    split <;> positivity
  rw [q_ground,stripPrice,RealBox.q]
  simp only [box] at hq ⊢
  linarith only [hp,hq,dummy_price (I:=I) H v]

theorem ext_point (h : Admits (box n d A t b) Hᶜ) (ht : 0 ≤ t) (ha : 0 ≤ A)
    (p : Site n) {N : ℕ} (hn : 0 < N)
    (he : ∀ i ∈ I,groundedEnds i = 0) (hw : ∀ i ∈ I, |(i.1.val:ℝ) - a| ≤ W)
    (hi : ∀ x ∈ Icc (-(N:ℤ)) N,∀ y ∈ Icc (-(N:ℤ)) N,
      ∃ i∈I,node i=((node p).1+x,(node p).2+y))
    {V : ℝ} (hv : (∫ x,(∑ i ∈ I,x i)^2 ∂(ground (box n d A t b) H).law) ≤ V) :
    (∫ x,(extension (ground (box n d A t b) H) I x p)^2 ∂(ground (box n d A t b) H).law) ≤
      524288*(V+stripPrice d W I.card)/(N:ℝ)^4 := by
  have hg := ground_grounded _ _ h
  exact point_extension hg (ground_positive _ _ (fun _ => ha)) hv
    (strip_bound h.1 ht H he hw) hn
    (fun x hx => ext_avg (admits_all hg I) ht x hx p N he hi)

end Debye.Pins
