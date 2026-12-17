import DBRatioWeft
/-! Exact insertion in the two random trails. The only history-dependent
hypotheses are an actual local trace bound and a comparison of two field
covariances. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid.Trail
open Slits Pins
variable {n N R a h i j : ℕ} {c y x : Site n} 
  {d M Z V bK t A : ℝ} {H U : Finset (Site n)}
  {P : Vessel (Site n)} {D : RealBox (Site n)}

def Trace (B : RealBox (Site n)) (H : Finset (Site n)) (c:Site n) (N R:ℕ) (V:ℝ) : Prop :=
  ∀ S ⊆ region c (13*R*N),S.card ≤ 81*N^2 →
    (∫ x,(∑ i∈S,wipe H x i)^2 ∂(ground B H).law) ≤ V*(N:ℝ)^4

lemma Room.small_card (hm : Room c N R) (hR : 10000 ≤ R) (hN : 0<N)
    (hx : rangeOf c x ≤ 12*(R*N)) :
    (region x (4*N)).card ≤ 81*N^2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hm.side hR hx
  let Q : SquareBlock n (2*(4*N)+1) :=
    ⟨(x.1.val-4*N,x.2.val-4*N),by dsimp;omega,by dsimp;omega⟩
  have he : region x (4*N)=Q.points := by
    ext i
    rw [in_region,range_le,Q.inside]
    simp only [Q]
    omega
  rw [he,Q.count]
  exact (Nat.pow_le_pow_left (show 2*(4*N)+1 ≤ 9*N by omega) 2).trans_eq (by ring)

lemma small_sub (hR : 10000 ≤ R) (hx : rangeOf c x ≤ 12*(R*N)) :
    region x (4*N) ⊆ region c (13*R*N) := by
  intro i hi
  rw [in_region] at hi ⊢
  have hh := tri c x i
  have hh' := Nat.mul_le_mul_right N hR
  rw [mul_assoc];omega

variable (X : Trail c N R 0 (8*R*N)) (Y : Trail c N R (4*R*N) (11*R*N))
    (w v : Token R)


lemma ready (hm : Room c N R)
    (ho : Focus P.B (box n d A t .N) (region c (13*R*N))) (hχ : Trace P.B H c N R V)
    (hu : ∀ z∈U,X.Marked w z ∨ Y.Marked v z)
    (hx : X.Arm w x ∨ Y.Arm v x) {S : Finset (Site n)} (hs : ∀ i∈S,rangeOf x i ≤ N) :
    Ready P.B H U S x N 6 d (V+81) t A .N := by
  have hx' : rangeOf c x ≤ 12*(R*N) := by
    rcases hx with h|h
    · have := X.inside w h;omega
    · have := Y.outside v h;omega
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hm.side X.large hx'
  have hm' := small_sub X.large hx'
  exact ⟨h₁,h₂,h₃,h₄,hs,X.lines Y w v x hu,ho.mono hm',by
    rw [add_sub_cancel_right]
    exact hχ _ hm' (hm.small_card X.large X.thick hx')⟩

theorem history (hi : 0 < i+j) : (X.track w i ∪ Y.track v j).Nonempty := by
  by_cases h : 0 < i
  · exact (X.ne w h).mono subset_union_left
  · exact (Y.ne v (show 0 < j by omega)).mono subset_union_right

theorem insert (P : Vessel (Site n)) (h : Config N d bK M Z t A)
    (hm : Room c N R)
    (ho : Focus P.B (box n d A t .N) (region c (13*R*N)))
    (hi : i ≤ R.sqrt) (hj : j ≤ R.sqrt) (hij : 0 < i+j)
    (he : H=X.track w i ∪ Y.track v j)
    (hχ : Trace P.B H c N R V)
    (hd : D.Grounded)
    (hl : ∀ x ∉ H,∀ y ∉ H, fieldCov (ground P.B H).law x y ≤ fieldCov D.law x y) :
    inc (P.table X.track Y.track (w,v)) i j ≤
      tally ((X.g.toPlan X.q h.unit X.large (price_nn h.small h.strength bK M (V+81) 6)).patch i w)
        ((Y.g.toPlan Y.q h.unit Y.large (price_nn h.small h.strength bK M (V+81) 6)).patch j v)
        (current D hd (((N:ℝ)⁻¹)^2) (sq_nonneg _)).kernel := by
  have hh : H.Nonempty := by rw [he];exact X.history Y w v hij
  obtain ⟨α,a,f,F,hf,hF,h₁,hf'⟩ := X.decomp w hi (price_nn h.small h.strength bK M (V+81) 6)
  obtain ⟨β,b,g,G,hg,hG,h₂,hg'⟩ := Y.decomp v hj (price_nn h.small h.strength bK M (V+81) 6)
  have hu : ∀ z∈H ∪ bank F ∪ bank G,X.Marked w z ∨ Y.Marked v z := by
    intro z hz
    have h' : z ∈ X.track w (i+1) ∪ Y.track v (j+1) := by
      rw [h₁,h₂]
      rw [he] at hz
      simp only [mem_union] at hz ⊢
      tauto
    exact (mem_union.mp h').imp (X.mark w) (Y.mark v)
  rw [hf',hg']
  refine Contours.pay (Slits.contours F G h (fun p=>X.ready Y w v hm ho hχ hu
    (.inl (hf p)) (hF p)) (fun p=>X.ready Y w v hm ho hχ hu (.inr (hg p)) (hG p))
    (fun p q => X.sep Y w v (hf p) (hg q)) hh hd ?_ ?_ ?_ ?_ hl) (History.pos _)
  · simp only [Vessel.table,he]
  · simp only [Vessel.table,he,h₁]
    congr 1;ext;simp only [mem_union];tauto
  · simp only [Vessel.table,he,h₂,union_assoc]
  · simp only [Vessel.table,he,h₁,h₂]
    congr 1;ext;simp only [mem_union];tauto

end Debye.Grid.Trail

