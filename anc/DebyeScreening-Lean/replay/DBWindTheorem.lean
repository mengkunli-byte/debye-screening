import DBWindRoom

/-! Transport of the logarithmic trace invoice to the original Dirichlet
law. The only assumption is one pair of real pin costs on a free square. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Cross
open Grid Pins Pins.Reindex
variable {m n R N d : ℕ} {β A r K : ℝ} {C : RealBox (Site d)}
    {T H O V J : Finset (Site m)} {f : Heights d → ℝ} {x : Cell}

open Pins.Winding
namespace Room
variable (G : Room d R n) {o h : ℕ} (hd : 0 < β) (ha : 0 ≤ A)

def price (β K : ℝ) := toll * theta (escape β) * Real.exp K

lemma price_pos (K : ℝ) (hd : 0 < β) : 0 < price β K :=
  mul_pos (mul_pos toll_pos (lt_of_lt_of_le zero_lt_one (theta_one (escape_pos hd))))
    (Real.exp_pos _)

theorem priced (hh : 4*R < h) (ho : h < o) (ho' : o ≤ 16*R)
    (hhK : (periodBox (centerPin R) hd ha).logPair (ringFence R h) (ringFence R o) ≤ K) :
    CompareCore (box d β A 0 .D) (origin R) R n (Real.pi/4) (price β K)
      (G.copies (freeLaw (centerPin R) β A)) := by
  intro L hl hs f hf
  let B := box d β A 0 .D
  let X := box (side R) β A 0 .N
  let P := periodBox (centerPin R) hd ha
  let Q := G.quilter hl hs
  let E (i : L) := G.index (hl i.2)
  let U := chamber R o
  let O := ringFence R o
  let V (i : L) := U.map (E i)
  let I := unionMap E O
  have hB : B.Grounded := grounded _ _ _ _ _ hd le_rfl (Or.inl rfl)
  have hm (i : L) : Inside (E i) B X U := G.inside (hl i.2) β A ho'
  have hD i : Q.D i = univ.map (E i) := rfl
  have hT i : Q.T i = (pad R).map (E i) := rfl
  have hp i : Q.p i = E i (centerPin R) := rfl
  have h₀ i : Match (E i) B X := (hm i).toMatch
  have hties : Q.ties B := ties h₀ hD hp (reach_p _)
  have hcut : Isolates X Oᶜ U := heart_cut (Subset.refl _) _ _ _ _
  have hiso : Islands B Iᶜ univ V := islands hm hcut hD
  have ht : pad R ⊆ U := pad_inside (hh.trans ho)
  have hv i : Q.T i ⊆ V i := map_subset_map.mpr ht
  have hx : Disjoint I Q.S := by
    apply disjoint_right.mpr
    intro y hy
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hy
    exact mem_compl.mp ((hiso.iso i hi).sub (hv i h))
  have hloss := islands_gap h₀ hD hT hB rfl rfl G.pos (hh.trans ho) ho' hx
  let F (i : L) := f i
  let g i := ∫ x,F i x ∂(freeLaw (centerPin R) β A).map (placed (E i))
  have htest i : TestOn (F i) (Q.T i) := G.places (hl i.2) (hf _ i.2)
  have hper i (x y : Heights d) (k : ℤ) (h : ∀ j∈Q.T i,y j=x j+2*Real.pi*k) :
      F i y = F i x := G.shift (hl i.2) (hf _ i.2) x y k h
  have hg i : 0 ≤ g i := integral_nonneg fun _ => (htest i).lo _
  have hlocal (r : ℝ) (hr : 0 < r) (_ : r ≤ 1) (i : L) :
      rat B (V i) (Q.T i) * windBill (Q.cut B r) (Q.D i) (Q.T i) (Q.gated F i) ≤
        Real.exp K * g i := by
    have pay := island_fee Q (E i) hd ha (h₀ i) (hD i) (hp i) hr.le (in_pad R)
      (htest i) (hper i)
    exact local_pay (E i) P (in_pad R) (ringFence_ne (ho.le.trans ho')) (ringFence_ne ho')
      (chamber_screen β A hh ho) hcut ht hhK
      (accurate _ (h₀ i) (hm i).mass (hm i).room) (hg i) pay
  have hh' := Q.compare hB (fun _ => ha) hties hx (escape_pos hd) hloss V hiso hv F htest hper
    (fun i => Real.exp K * g i) (fun i => mul_nonneg (Real.exp_pos _).le (hg i)) hlocal
  have he (v : Heights d) : (∏ x∈L,f x v) = ∏ i,F i v :=
    (prod_coe_sort (s:=L) (f:=fun x => f x v)).symm
  simp only [he]
  rw [←prod_coe_sort (s:=L)]
  refine hh'.trans_eq (prod_congr rfl (fun i _ => ?_))
  rw [Room.copies,dite_eq_left (hl i.2),←mul_assoc]
  rfl

end Room

end Debye.Cross
