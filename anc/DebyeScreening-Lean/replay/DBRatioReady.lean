import DBRatioSite

open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Slits
open Grid Pins

variable {n N ℓ : ℕ} {d A t bK M Z V : ℝ} {b : Wall} {H X J U : Finset (Site n)}
   {c i j : Site n} {Q : Vessel (Site n)} {B D : RealBox (Site n)}

lemma Ready.area (u : Ready B H U X c N ℓ d V t A b) (hN : 0<N) :
    ((region c (4*N)).card:ℝ) ≤ 81*(N:ℝ)^4 := by
  have h₁ := u.xl
  have h₂ := u.xr
  have h₃ := u.yl
  have h₄ := u.yr
  let P : SquareBlock n (2*(4*N)+1) :=
    ⟨(c.1.val-4*N,c.2.val-4*N),by dsimp;omega,by dsimp;omega⟩
  have he : region c (4*N)=P.points := by
    ext i
    rw [in_region,range_le,P.inside]
    simp only [P]
    omega
  have hl : (↑(2*(4*N)+1:ℕ):ℝ) ≤ 9*N := by
    exact_mod_cast (by omega : 2*(4*N)+1 ≤ 9*N)
  rw [he,P.count,Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2).trans ?_
  rw [mul_pow,show (9:ℝ)^2 = 81 by norm_num]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (by exact_mod_cast hN : 1 ≤ (N:ℝ)) (by norm_num)) (by norm_num)

lemma Ready.fee (u : Ready Q.B H U X c N ℓ d V t A b) (hN : 0<N)
    (hh : H.Nonempty) (hj : H ⊆ J) :
    (∫ x,(∑ i∈region c (4*N),x i)^2 ∂(ground Q.B J).law) ≤ V*(N:ℝ)^4 := by
  let E := region c (4*N)
  let v := fun i => if i ∈ E then (1:ℝ) else 0
  have hv (x : Heights n) : fieldSum v x = ∑ i∈E,x i := by
    simp [fieldSum,v,ite_mul]
  have hc := ground_cost (Q.interior J (hh.mono hj)) Q.pos v
  rw [← probe_ground (Q.interior J (hh.mono hj))] at hc
  have ho := ground_order (Q.interior H hh) Q.pos hj v
  have hl : (∫ x, (fieldSum (wipe H v) x)^2 ∂(ground Q.B H).law) ≤ (V-81)*(N:ℝ)^4 := by
    simp_rw [←wipe_sum,hv]
    exact u.chi
  have hq : ∑ i∈J,v i^2/2 ≤ 81*(N:ℝ)^4 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ J)
      (fun _ _ _ => by positivity)).trans ?_
    refine (sum_le_sum (g:=v) ?_).trans ?_
    · intro i _
      unfold v;split <;> norm_num
    simpa [v] using u.area hN
  simp_rw [hv] at hc
  exact hc.trans ((add_le_add (ho.trans hl) hq).trans_eq (by ring))

lemma Ready.localize (u : Ready Q.B H U X c N ℓ d V t A b)
    (w : Config N d bK M Z t A) (hh : H.Nonempty) (hj : H ⊆ J) (hc : J∪X⊆U) :
    Local Q.B J X c N ℓ d bK M Z V t A b := by
  refine ⟨w.pos,w.small,w.unit,w.mass,w.mass_cap,w.act,w.strength,w.act_cap,
    u.xl,u.xr,u.yl,u.yr,u.pins,?_,u.focus,u.fee w.unit hh hj⟩
  obtain ⟨L,T,hLT,ht⟩ := u.lines
  exact ⟨L,T,hLT,fun i hi => ht i (hc hi)⟩

end Debye.Slits
