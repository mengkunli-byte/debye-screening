import DBTubeDamp
import DBTubeInner

/-! Patch comparison on the complete box and the live square of an
isolated strip. All constants are common to all strip aspect ratios,
and the minimum sufficiently large radius may depend on the level. -/
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical
namespace Debye.Cross.Cordon
open Grid
variable {r J N n k : ℕ} {D : Strip} {η d z bK C K : ℝ}

open RealBox

def PaidChi (d z bK K : ℝ) : Prop :=
  ∀ N n : ℕ, 16 ≤ N → (N:ℝ)*K ≤ n → ∀ t : ℝ, 1 ≤ t*n^2 →
    ∀ u : Heights n, (∫ x,(fieldSum u x)^2 ∂(box n d (act d z bK (mesh N)) t .N).law) ≤
      K*((N:ℝ)^2 * ∑ i,(u i)^2 + Real.exp (-t*n^2/K)*(∑ i,u i)^2)

lemma support_count (P : SquareBlock n k) {S : Finset (Site n)} (hS : S ⊆ P.points) :
    (∑ i : Site k, if P.put i ∈ S then (1:ℝ) else 0) = S.card := by
  rw [←sum_map (f:=fun i => if i ∈ S then (1:ℝ) else 0),←sum_filter]
  have he : (univ.map P.put).filter (· ∈ S) = S := by
    ext i
    exact ⟨fun hi => (mem_filter.mp hi).2,fun hi => mem_filter.mpr ⟨hS hi,hi⟩⟩
  rw [he]
  simp

lemma chi_sub (h : PaidChi d z bK K) (hk : 0 < K) (hd : 0 < d) (hz : 0 < z)
    (hn : 16 ≤ N) {t : ℝ} (ht : 0 < t) (hp : Paid t K N k)
    (P : SquareBlock n k) (B : RealBox (Site n))
    (hs : B.bonds ⊆ bonds n)
    (he : ∀ e ∈ bonds n, e.1 ∈ P.points → e.2 ∈ P.points → e ∈ B.bonds)
    (hm : ∀ i,B.mass i=t) (hk' : B.K = stiffness d)
    (ha : ∀ i,B.activity i = act d z bK (mesh N))
    {S : Finset (Site n)} (hS : S ⊆ P.points) :
    (∫ x,(∑ i ∈ S,x i)^2 ∂B.law) ≤ 2*K*N^2*S.card := by
  have hr : 0 ≤ act d z bK (mesh N) := by unfold act mesh amplitude; positivity
  refine (Pins.subbox P B hd hr ht hs he hm hk' ha hS).trans
    ((h N k hn hp.1 t hp.2.1 _).trans ?_)
  have heq (i : Site k) :
      (if P.put i ∈ S then (1:ℝ) else 0)^2 = if P.put i ∈ S then 1 else 0 := by
    split <;> simp
  simp only [heq,support_count P hS]
  have h₁ : (S.card:ℝ) ≤ (k:ℝ)^2 := by
    exact_mod_cast (card_le_card hS).trans_eq P.count
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le).trans hp.2.2
  linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ K*S.card by positivity)]

def allBlock (n : ℕ) : SquareBlock n n := ⟨(0,0),by simp,by simp⟩

lemma strip_size (hD : Eligible (unitZone (4*r)) η r J D) :
    r*N ≤ (200 * 2^J) * ((2 * half D+1)*N) := by
  rw [←mul_assoc]
  apply Nat.mul_le_mul_right
  have h : r < (D.r+1) * 2^J :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (by have := hD.1;omega)
  have h' := Nat.mul_le_mul_right (2^J)
    (show D.r+1 ≤ 200*(2*half D + 1) by unfold half; omega)
  exact (h.le.trans h').trans_eq (by ring)

theorem wall_limit (h : Grid.SLoss d z bK C) (hc : 0 ≤ C) (hd : 0 < d)
    (hd1 : d < 1) (hz : 0 < z) :
    ∃ t K L C' : ℝ, 0 < t ∧ 0 < K ∧ 0 < L ∧ 0 ≤ C' ∧ WallLimit d z bK t K L C' := by
  obtain ⟨t,K₀,L,ht,hk₀,hl,hw⟩ := wall_lower (z:=z) (bK:=bK) hd hd1
  obtain ⟨K,hk,hK⟩ := h.realChi hc hd hz
  refine ⟨t,K₀,L,2*K,ht,hk₀,hl,by positivity,?_⟩
  intro η hη J
  filter_upwards [hw η hη J, pay_limit hk (200 * 2^J) (by positivity),
    eventually_ge_atTop (2000 * 2^J : ℕ),eventually_gt_atTop 0] with r hw hp hr hr'
  filter_upwards [hw,eventually_ge_atTop (16:ℕ)] with N hw hn
  intro b
  have hN : 0 < N := by omega
  have hT : 0 < heat (4*r)*(mesh N)^2 := by
    have := heat_pos (show 0 < 4*r by omega)
    unfold mesh
    positivity
  constructor
  · refine ⟨(hw b).1,?_⟩
    intro I _
    let m := Cross.side (4*r*N)
    have he : r*N ≤ (200 * 2^J)*m := by
      exact (show r*N ≤ m by unfold m Cross.side; ring_nf;omega).trans
        (Nat.le_mul_of_pos_left _ (by positivity))
    refine chi_sub hK hk hd hz hn hT (hp N hN m he le_rfl) (allBlock m) _
      (Subset.refl _) (fun _ he _ _=>he) (fun _=>add_zero _) rfl (fun _=>rfl) ?_
    intro i _
    rw [SquareBlock.inside]
    simp [allBlock]
  intro D hD
  refine ⟨(hw b).2 D hD,?_⟩
  have hd' : 2000 ≤ D.r := le_trans ((Nat.le_div_iff_mul_le (by positivity)).mpr hr) hD.1
  obtain ⟨P,hP,hR⟩ := strip_box b hN hr' hD hd'
  intro I hI
  exact chi_sub hK hk hd hz hn hT (hp N hN _ (strip_size hD) P.le) P _
    (filter_subset _ _) (fun _ he hx hy => mem_filter.mpr ⟨he,hR _ hx,hR _ hy⟩)
    (fun _=>add_zero _) rfl (fun _=>rfl) (hP I hI)

#print axioms wall_limit
end Debye.Cross.Cordon
