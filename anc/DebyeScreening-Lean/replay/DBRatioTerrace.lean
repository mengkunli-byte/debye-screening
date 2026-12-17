import DBPinTrail
import DBRatioContours
/-! Radial alternatives for a pair of trails, including the pins after the
insertion. Distances are computed before any rescaling. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid.Trail
open Slits Pins
variable {n N R a h i j : ℕ} {c y x : Site n} 
  {d M Z V bK t A : ℝ} {H U : Finset (Site n)}
  {P : Vessel (Site n)} {D : RealBox (Site n)}


lemma sym (i j : Site n) : rangeOf i j = rangeOf j i := by
  simp only [rangeOf,Nat.dist]; omega

lemma tri (i j k : Site n) : rangeOf i k ≤ rangeOf i j + rangeOf j k := by
  have h₁ := range_le.mp (le_refl (rangeOf i j))
  have h₂ := range_le.mp (le_refl (rangeOf j k))
  apply range_le.mpr;omega

variable (T : Trail c N R a h) (ω : Token R)

def Arm (x : Site n) : Prop :=
  (∃ j, x=T.g.pool.eye j) ∨ rangeOf c x=h+ω.2.val*N

def Marked (x : Site n) : Prop :=
  (∃ j,x∈T.g.pool.seen j) ∨ rangeOf c x=h+ω.2.val*N

lemma mark (hx : x ∈ T.track ω i) : T.Marked ω x := by
  rcases (T.mem_track ω).mp hx with ⟨j,_,_,h⟩ | ⟨_,h⟩
  · exact .inl ⟨_,h⟩
  · exact .inr (mem_filter.mp h).2

lemma close_mark (hx : T.Marked ω x) : ∃ y,T.Arm ω y ∧ rangeOf y x ≤ N := by
  rcases hx with ⟨j,hx⟩|hx
  · exact ⟨_,.inl ⟨j,rfl⟩,(T.g.sites _ _ hx).1⟩
  · exact ⟨x,.inr hx,by simp [rangeOf,Nat.dist]⟩

include T in
lemma depth : 10000*N ≤ R*N := Nat.mul_le_mul_right N T.large

include T in
lemma thick : 0 < N := T.g.pool.row.pos

variable (X : Trail c N R 0 (8*R*N)) (Y : Trail c N R (4*R*N) (11*R*N))
    (w v : Token R)

lemma inside (hx : X.Arm w x) :
    rangeOf c x ≤ R*N ∨ 8*(R*N) ≤ rangeOf c x ∧ rangeOf c x ≤ 9*(R*N) := by
  rcases hx with ⟨p,rfl⟩|hx
  · simpa only [zero_add] using Or.inl ((X.g.range p).2)
  · have h := Nat.mul_le_mul_right N w.2.isLt.le
    rw [hx,mul_assoc]; omega

lemma outside (hy : Y.Arm v y) :
    4*(R*N) ≤ rangeOf c y ∧ rangeOf c y ≤ 5*(R*N) ∨
    11*(R*N) ≤ rangeOf c y ∧ rangeOf c y ≤ 12*(R*N) := by
  rcases hy with ⟨p,rfl⟩|hy
  · have h := Y.g.range p;have he : 4*R*N=4*(R*N) := mul_assoc _ _ _;omega
  · have h := Nat.mul_le_mul_right N v.2.isLt.le
    rw [hy,mul_assoc]; omega

lemma sep (hx : X.Arm w x) (hy : Y.Arm v y) : 10*N ≤ rangeOf x y := by
  have hi := X.inside w hx
  have ho := Y.outside v hy
  have ht := tri c x y
  have ht' := tri c y x
  rw [sym y x] at ht'
  have hd := X.depth
  omega

lemma apart (i j : ℕ) : Disjoint (X.track w i) (Y.track v j) := by
  apply disjoint_left.mpr
  intro u hu hv
  obtain ⟨x,hx,hu⟩ := X.close_mark w (X.mark w hu)
  obtain ⟨y,hy,hv⟩ := Y.close_mark v (Y.mark v hv)
  have hh := X.sep Y w v hx hy
  have ht := tri x u y
  rw [sym u y] at ht
  have hN := X.thick
  omega

lemma far (hx : X.Arm w x) (hy : y ∈ Y.track v j) : 4*N < rangeOf x y := by
  obtain ⟨u,hu,hv⟩ := Y.close_mark v (Y.mark v hy)
  have hh := X.sep Y w v hx hu
  have ht := tri x y u
  rw [sym y u] at ht
  have hN := X.thick
  omega

structure Room (c:Site n) (N R:ℕ) : Prop where
  xl : 13*R*N ≤ c.1.val
  xr : c.1.val+13*R*N < n
  yl : 13*R*N ≤ c.2.val
  yr : c.2.val+13*R*N < n

lemma Room.side (h : Room c N R) (hR : 10000≤R) (hx : rangeOf c x ≤ 12*(R*N)) :
    5*N ≤ x.1.val ∧ x.1.val+5*N < n ∧ 5*N ≤ x.2.val ∧ x.2.val+5*N < n := by
  rcases h with ⟨a,b,q,d⟩
  rw [mul_assoc] at a b q d
  have ht := Nat.mul_le_mul_right N hR
  rw [range_le] at hx
  omega

end Debye.Grid.Trail

