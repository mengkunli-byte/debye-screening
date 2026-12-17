import DBGridFree
import DBHarmonicGrid

/-! Orthogonal cost at edges crossing two cells. -/
open Finset
noncomputable section
namespace Debye.Grid
open Shell
variable {n r : ℕ} {s : Finset (Site n)}

def Cuts (s : Finset (Site n)) := ∀ i, 0 < groundedEnds i → i ∈ s

lemma Cuts.inside (h : Cuts s) {i : Site n} (hi : i ∉ s) :
    0 < i.1.val ∧ i.1.val+1 < n ∧ 0 < i.2.val ∧ i.2.val+1 < n := by
  have h' : ¬ 0 < groundedEnds i := fun h' => hi (h _ h')
  unfold groundedEnds at h'
  split_ifs at h' <;> omega

lemma remainR (h : Cuts s) {p : Site n} (hp : p ∉ s)
    {i : Site r} {z : Site (r*n)} (he : step (slot i p) z) :
    ∃ q, z = slot i q ∧ step p q := by
  have hi := h.inside hp
  unfold step at he
  simp only [slot,finProdFinEquiv_apply_val] at he
  rcases he with he|he
  · refine ⟨(⟨p.1.val+1,by omega⟩,p.2),Prod.ext (Fin.ext ?_) (Fin.ext ?_),Or.inl ⟨rfl,rfl⟩⟩ <;>
      simp only [slot,finProdFinEquiv_apply_val] <;> omega
  · refine ⟨(p.1,⟨p.2.val+1,by omega⟩),Prod.ext (Fin.ext ?_) (Fin.ext ?_),Or.inr ⟨rfl,rfl⟩⟩ <;>
      simp only [slot,finProdFinEquiv_apply_val] <;> omega

lemma remainL (h : Cuts s) {p : Site n} (hp : p ∉ s)
    {i : Site r} {z : Site (r*n)} (he : step z (slot i p)) :
    ∃ q, z = slot i q ∧ step q p := by
  have hi := h.inside hp
  unfold step at he
  simp only [slot,finProdFinEquiv_apply_val] at he
  rcases he with he|he
  · refine ⟨(⟨p.1.val-1,by omega⟩,p.2),Prod.ext (Fin.ext ?_) (Fin.ext ?_),Or.inl ⟨?_,rfl⟩⟩ <;>
      simp only [slot,finProdFinEquiv_apply_val] <;> omega
  · refine ⟨(p.1,⟨p.2.val-1,by omega⟩),Prod.ext (Fin.ext ?_) (Fin.ext ?_),Or.inr ⟨rfl,?_⟩⟩ <;>
      simp only [slot,finProdFinEquiv_apply_val] <;> omega

def intern : Site r × (Site n × Site n) ↪ Site (r*n) × Site (r*n) where
  toFun a := (slot a.1 a.2.1, slot a.1 a.2.2)
  inj' := by
    intro a b he
    have hu := slot_inj (congrArg Prod.fst he)
    have hv := slot_inj (congrArg Prod.snd he)
    exact Prod.ext hu.1 (Prod.ext hu.2 hv.2)

theorem cost_split (hs : s.Nonempty) (hc : Cuts s) (x : Heights (r*n)) :
    grad x = grad (harmonicGrid hs x) +
      ∑ i : Site r, grad (localPart hs (inCell i x)) := by
  apply sub_eq_iff_eq_add'.mp
  let B := (univ : Finset (Site r)) ×ˢ bonds n
  let f := fun e => diffCost x e - diffCost (harmonicGrid hs x) e
  have hsub : B.map intern ⊆ bonds (r*n) := by
    intro e he
    obtain ⟨⟨i,v⟩,hiv,rfl⟩ := mem_map.mp he
    exact slot_edge i _ (mem_product.mp hiv).2
  have hz : ∀ e ∈ bonds (r*n), e ∉ B.map intern → f e = 0 := by
    rintro ⟨a,b⟩ hab he
    rw [mem_bonds] at hab
    obtain ⟨i,p,rfl⟩ := slot_surj a
    obtain ⟨j,q,rfl⟩ := slot_surj b
    have hp : p ∈ s := by
      by_contra hn
      obtain ⟨w,hw,he'⟩ := remainR hc hn hab
      apply he
      refine mem_map.mpr ⟨(i,p,w), mem_product.mpr ⟨mem_univ _,(mem_bonds _).mpr he'⟩,?_⟩
      exact Prod.ext rfl hw.symm
    have hq : q ∈ s := by
      by_contra hn
      obtain ⟨w,hw,he'⟩ := remainL hc hn hab
      apply he
      refine mem_map.mpr ⟨(j,w,q), mem_product.mpr ⟨mem_univ _,(mem_bonds _).mpr he'⟩,?_⟩
      exact Prod.ext hw.symm rfl
    simp only [f,diffCost,grid_coe,exterior_value hs _ _ hp,exterior_value hs _ _ hq]
    exact sub_self _
  rw [grad,grad,← sum_sub_distrib]
  change ∑ e ∈ bonds (r*n), f e = _
  rw [← sum_subset hsub hz, sum_map, sum_product]
  refine sum_congr rfl fun i _ => ?_
  simp only [f,sum_sub_distrib]
  change grad (inCell i x) - grad (inCell i (harmonicGrid hs x)) = _
  rw [harmonic_cell, extend_split hs (inCell i x),add_sub_cancel_left]

lemma neumann_cost (d : ℝ) (x : Heights n) :
    (box n d 0 0 .N).q x = stiffness d * grad x := by
  simp [RealBox.q,box,grad,diffCost,mul_sum]

lemma local_cost (hs : s.Nonempty) (hc : Cuts s) (d : ℝ) (x : Heights n) :
    (box n d 0 0 .D).q (localPart hs x) = stiffness d * grad (localPart hs x) := by
  have h : ∀ i : Site n, (box n d 0 0 .D).mass i * (localPart hs x i)^2 = 0 := by
    intro i
    rcases Nat.eq_zero_or_pos (groundedEnds i) with hi|hi
    · simp [box,hi]
    · simp [component_value hs x i (hc i hi)]
  rw [RealBox.q, sum_eq_zero (fun i _ => h i), zero_add]
  simp [box,grad,diffCost,mul_sum]

def shiftOut (p : Site n) (x : Heights n) := fun i => x i - x p

lemma shift_cost (p : Site n) (d : ℝ) (x : Heights n) :
    (anchor p d).q (shiftOut p x) = stiffness d * grad x := by
  rw [anchor_q,neumann_cost]
  unfold shiftOut
  rw [grad_adjust,sub_self]
  ring

lemma cell_average_cost (hn : 0 < n) (hs : n^2 ≤ 2*s.card) (x : Heights n) :
    (regionMean s x - fullMean x)^2 ≤ 8 * grad x := by
  have hb : 0 < s.card := by nlinarith
  have h' : (n : ℝ)^2 ≤ 2 * s.card := by exact_mod_cast hs
  apply le_of_mul_le_mul_left _ (show 0 < (s.card:ℝ) by positivity)
  nlinarith only [region_trace hn x s hb, mul_le_mul_of_nonneg_right h' (grad_nonneg x)]

def patchRead (h : s.Nonempty) : Heights n →ₗ[ℝ] Heights n where
  toFun x i := extension h x i - regionMean s x
  map_add' x y := by
    ext i
    simp only [map_add,Pi.add_apply,regionMean,sum_add_distrib,add_div]
    ring
  map_smul' c y := by
    ext i
    simp only [map_smul,RingHom.id_apply,Pi.smul_apply,smul_eq_mul,regionMean,← mul_sum]
    ring

lemma region_shift (hs : s.Nonempty) (p : Site n) (x : Heights n) :
    regionMean s (shiftOut p x) = regionMean s x - x p := by
  have hp : (s.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr hs)).ne'
  unfold shiftOut regionMean
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div,
    mul_div_cancel_left₀ _ hp]

lemma patch_eq (hs : s.Nonempty) (p : Site n) (x : Heights n) (i : Site n) :
    patchRead hs (shiftOut p x) i = extension hs x i - regionMean s x := by
  have he : shiftOut p x = x - (fun _ => x p) := rfl
  change extension hs (shiftOut p x) i - regionMean s (shiftOut p x) = _
  rw [region_shift hs,he,map_sub,extension_const,Pi.sub_apply]
  ring

lemma patch_bound (hs : s.Nonempty) (hc : n^2 ≤ 2*s.card) (x : Heights n)
    {i : Site n} {R : ℕ} (hi : ∀ j ∈ s, R ≤ shellIdx i j)
    (hr : 2*R ≤ n) (hl : n ≤ 64*(R+1)) :
    (patchRead hs x i)^2 ≤ 6400 * grad x := by
  have ht : regionMean s (extension hs x) = regionMean s x :=
    congrArg (fun a : ℝ => a/(s.card:ℝ)) (sum_congr rfl (exterior_value hs x))
  have hh := (extend_harmonic hs x hi).collar hr hl s hc
  rw [ht] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (extend_contract hs x) (by norm_num))

end Debye.Grid

