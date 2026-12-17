import DBTubePlane
/-! Only bonds incident to the rectangle matter in the restricted
polar form. Unused spins (including isolated spins in a strip comparison)
produce zero in this calculation. -/
open Finset
open scoped Classical
noncomputable section
namespace Debye.Tube
open Grid Grid.Poisson RealBox

variable {m N : ℕ} {I : Site m → Prop} {B : RealBox (Site m)} {τ d : ℝ}

def turn (b : Bool) (p : Point) := if b then p.swap else p

def shift (b a : Bool) (u z : Point) := turn b (turn a (u+z))

lemma shift_inj (b a : Bool) (u : Point) : Function.Injective (shift b a u) := by
  intro x y h
  cases b <;> cases a <;> simpa [shift,turn] using h

lemma shift_lap (b a : Bool) (u z : Point) (v : Point → ℝ) :
    lap v (shift b a u z) = lap (fun p => v (shift b a u p)) z := by
  obtain ⟨u₁,u₂⟩ := u
  obtain ⟨z₁,z₂⟩ := z
  cases b <;> cases a <;> simp [lap,four,shift,turn,Prod.mk_add_mk] <;> ring_nf

lemma sum_local {f : Site m → ℝ} (e : Tiles N ≃ Subtype I)
    (ho : ∀ i, ¬ I i → f i = 0) :
    ∑ i,f i = ∑ j,f (e j).val := by
  rw [←Fintype.sum_subtype_add_sum_subtype I f,← e.sum_comp (fun i=>f i.val),
    sum_eq_zero (s:=(univ : Finset {j // ¬ I j})) (fun i _ => ho i.val i.property),add_zero]

lemma fill_off (x : InPatch I) {i} (hi : ¬ I i) : fill I x i = 0 := by
  simp [fill,join_at,hi]

lemma shift_ext (e : Tiles N ≃ Subtype I) (a b : Bool) (p : Point)
    (hp : ∀i,node (e i).val = shift b a p (pt i)) (x : InPatch I) (z : Point) :
    zeroExt (fill I x) (shift b a p z) = extField e x z := by
  rw [zeroExt,sum_local e (fun i hi => by simp [fill_off x hi])]
  exact sum_congr rfl fun i _ => by simp only [hp,shift_inj b a p |>.eq_iff,fill_at]

structure Active (B : RealBox (Site m)) (I : Site m → Prop) (d τ : ℝ) : Prop where
  mass : ∀ i,B.mass i = τ
  stiff : B.K = stiffness d
  small : B.bonds ⊆ Grid.bonds m
  live : ∀ e ∈ Grid.bonds m,I e.1 ∨ I e.2 → e ∈ B.bonds
  ends : ∀ i,I i → groundedEnds i = 0

lemma Active.polar (h : Active B I d τ) (x y : InPatch I) :
    B.polar (fill I x) (fill I y) =
      (∑ i, τ * (fill I x i) * (fill I y i)) +
      (box m d 0 0 .D).polar (fill I x) (fill I y) := by
  have hz (i) (_ : i ∈ univ) :
      (box m d 0 0 .D).mass i * fill I x i * fill I y i = 0 := by
    by_cases hi : I i
    · simp [box,h.ends i hi]
    simp [fill_off x hi]
  rw [RealBox.polar,RealBox.polar,sum_eq_zero hz,zero_add]
  simp only [h.mass,h.stiff]
  congr 1
  apply sum_subset h.small
  intro e he hn
  have hi : ¬ I e.1 := fun hh=>hn (h.live e he (.inl hh))
  have hj : ¬ I e.2 := fun hh=>hn (h.live e he (.inr hh))
  simp [fill_off x hi,fill_off x hj]

theorem Active.model (h : Active B I d τ) (e : Tiles N ≃ Subtype I) (a b : Bool) (p : Point)
    (hp : ∀i,node (e i).val = shift b a p (pt i)) : Model B I d τ e := by
  intro x y
  rw [form_apply,h.polar,polar_lap,sum_local e (fun i hi=>by simp [fill_off x hi]),
    sum_local e (f:=fun i=>lap (zeroExt (fill I x)) (node i)*fill I y i)
      (fun i hi=>by simp [fill_off y hi]),mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have he : (fun p' => zeroExt (fill I x) (shift b a p p')) = extField e x :=
    funext (shift_ext e a b p hp x)
  rw [fill_at,fill_at,hp,shift_lap,he]
  ring
end Debye.Tube
