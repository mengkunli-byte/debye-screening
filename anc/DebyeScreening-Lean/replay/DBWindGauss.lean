import DBWindDecay

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins
open RealBox

lemma peak {f : ℝ → ℝ} (hp : ∀ t,0 < f t) (hb : ∃ C,∀ t,f t ≤ C)
    (he : ∀ t,f (-t) = f t)
    (hd : ∀ t, f 1 * (f t + f (-t)) ≤ (f (1+t)+f (1-t))*f 0) :
    f 1 ≤ f 0 := by
  obtain ⟨C,hC⟩ := hb
  have hh : BddAbove (Set.range f) := ⟨C,by rintro _ ⟨x,rfl⟩; exact hC _⟩
  let M := ⨆ t,f t
  have hu t : f t ≤ M := le_ciSup hh _
  have hm : M ≤ M * f 0 / f 1 := by
    apply ciSup_le
    intro t
    rw [le_div_iff₀ (hp _)]
    have hx := hd t
    rw [he] at hx
    linarith only [hx,mul_le_mul_of_nonneg_right (hu (1+t)) (hp 0).le,
      mul_le_mul_of_nonneg_right (hu (1-t)) (hp 0).le]
  exact le_of_mul_le_mul_left ((le_div_iff₀ (hp _)).mp hm) ((hp 0).trans_le (hu 0))

variable {ι : Type} [DecidableEq ι] [Fintype ι] {B : RealBox ι} {I : Finset ι}
    {E : ℝ} {L : (ι → ℝ) →ₗ[ℝ] ℝ} {y : ι → ℝ}

def discount (B : RealBox ι) (ha : ∀ i,0 ≤ B.activity i)
    (L : (ι → ℝ) →ₗ[ℝ] ℝ) (E : ℝ) : Aligned ι where
  q x := B.q x - E*(L x)^2
  activity := B.activity
  par x z := by rw [map_add,map_sub]; linarith only [B.par x z]
  cont := B.q_cont.sub (continuous_const.mul (L.continuous_of_finiteDimensional.pow _))
  nonneg := ha

lemma discount_fiber (ha : ∀ i,0 ≤ B.activity i)
    (hz : ∀ v,L (put I v) = 0) (x θ : ι → ℝ) :
    (discount B ha L E).fiber (put I).toAddMonoidHom x θ =
      fun v => (B.aligned ha).fiber (put I).toAddMonoidHom x θ v *
        Real.exp (E * (L x)^2 / 2) := by
  ext v
  simp only [Aligned.fiber,Aligned.weight,discount,aligned,map_add,LinearMap.toAddMonoidHom_coe,
    hz,add_zero,←Real.exp_add]
  congr 1
  ring

lemma Admits.discount_bound (h : Admits B I) (ha : ∀ i,0 ≤ B.activity i)
    (hz : ∀ v,L (put I v) = 0) (he : E * (L y)^2 = E)
    (hl : ∀ v,E ≤ B.q (y+put I v)) :
    fibre B I y * Real.exp (E/2) ≤ fibre B I 0 := by
  let A := discount B ha L E
  let f := fun t : ℝ => A.mass (put I).toAddMonoidHom (t • y) 0 volume
  have hi (x θ : ι → ℝ) : Integrable (A.fiber (put I).toAddMonoidHom x θ) := by
    rw [show A = _ from (rfl : A = discount B ha L E),discount_fiber ha hz]
    exact (h.integrable ha x θ).mul_const _
  have hf (t : ℝ) : f t = fibre B I (t • y)*Real.exp (t^2*E/2) := by
    change (∫ u,(discount B ha L E).fiber (put I).toAddMonoidHom (t • y) 0 u) = _
    rw [discount_fiber ha hz,integral_mul_const]
    change (B.aligned ha).mass (put I).toAddMonoidHom _ _ volume * _ = _
    rw [aligned_fibre,map_smul,smul_eq_mul,mul_pow,
      show E * (t^2*(L y)^2) = t^2*E from by rw [←mul_assoc,mul_comm E,mul_assoc,he]]
  have hb : ∃ C, ∀ t,f t ≤ C := by
    obtain ⟨C,hC⟩ := h.weak_gauss ha
    refine ⟨C,fun t => ?_⟩
    rw [hf]
    apply hC
    intro v
    by_cases ht : t = 0
    · simpa only [ht,zero_pow (by decide : 2 ≠ 0),zero_mul] using h.q0 (t • y + put I v)
    have hq := mul_le_mul_of_nonneg_left (hl (t⁻¹ • v)) (sq_nonneg t)
    rwa [← B.q_smul,smul_add,map_smul,smul_inv_smul₀ ht] at hq
  have hp (t) : 0 < f t := by rw [hf]; exact mul_pos (h.pos ha _) (Real.exp_pos _)
  have hev t : f (-t) = f t := by rw [hf,hf,neg_smul,fibre_even,neg_sq]
  have hd (t : ℝ) : f 1 * (f t + f (-t)) ≤ (f (1+t)+f (1-t))*f 0 := by
    unfold f
    rw [one_smul,neg_smul,add_smul,sub_smul,one_smul,zero_smul]
    exact A.displaced _ _ _ _ (replica_real I)
      (put I).continuous_of_finiteDimensional.measurable hi
  simpa only [hf,one_smul,zero_smul,one_pow,one_mul,zero_pow (by decide : 2 ≠ 0),
    zero_mul,zero_div,Real.exp_zero,mul_one] using peak hp hb hev hd

lemma Admits.gauss (h : Admits B I) (ha : ∀ i,0 ≤ B.activity i)
    (hl : ∀ v,E ≤ B.q (y+put I v)) :
    fibre B I y * Real.exp (E/2) ≤ fibre B I 0 := by
  by_cases hz : ∀ i ∉ I,y i = 0
  · let u : I → ℝ := fun i => y i
    have he : put I u = y := by
      ext i
      by_cases hi : i ∈ I
      · exact put_mem _ hi
      exact (put_not u hi).trans (hz i hi).symm
    have hm := hl (-u)
    rw [map_neg,he,add_neg_cancel] at hm
    have hp : E ≤ 0 := by simpa [RealBox.q] using hm
    have hx : fibre B I y = fibre B I 0 := by
      unfold fibre
      simp_rw [zero_add,← he,← map_add]
      exact integral_add_left_eq_self (fun v => B.weight (put I v)) u
    rw [hx]
    exact mul_le_of_le_one_right (h.pos ha _).le (Real.exp_le_one_iff.mpr (by linarith))
  push Not at hz
  obtain ⟨i,hi,hp⟩ := hz
  let L : (ι → ℝ) →ₗ[ℝ] ℝ := (y i)⁻¹ • (LinearMap.proj i)
  exact h.discount_bound ha (L:=L) (fun v => by simp [L,put_not v hi])
    (by simp [L,inv_mul_cancel₀ hp]) hl

lemma Admits.peak (h : Admits B I) (ha : ∀ i,0 ≤ B.activity i) (y : ι → ℝ) :
    fibre B I y ≤ fibre B I 0 := by
  simpa using h.gauss ha (y:=y) (E:=0) (fun _ => h.q0 _)

end Debye.Pins
