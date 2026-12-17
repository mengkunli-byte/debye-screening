import DBTubeFrame
/-! The prescribed start and end windows, in both coordinate orientations. -/
open Finset
open scoped Classical
noncomputable section
namespace Debye.Tube
open Grid Grid.Poisson Cross Cross.Cordon

variable {m s N : ℕ} {x : Cell} {a : Dir} {b : Bool} {I : Site m → Prop}

def face (e : Tiles N ≃ Subtype I) (j : Fin 13) : Site N ↪ Subtype I :=
  ⟨fun i=>e (j,i),fun _ _ h=>congrArg Prod.snd (e.injective h)⟩

lemma sum_face (e : Tiles N ≃ Subtype I) (j : Fin 13) (u : RealBox.InPatch I) :
    (∑ i ∈ univ.map (face e j),u i) = rod e j u := by rw [sum_map,rod_at];rfl

lemma around_cell (j : Fin 13) (a : Dir) (hr : Roomy s x) :
    localTo 6 (rotate a.1 x) ((base x a).1+j.val,(base x a).2) := by
  dsimp only [localTo,base]
  have hj := j.isLt
  have hu := (hr.rotated a.1).1
  split <;> omega

lemma near (hr : Roomy s x) (hN : 0<N) (j : Tiles N) {i : Site m}
    (h : node i = landing j x a b) : i ∈ patch m b N x := by
  have ht := around_cell j.1 a hr
  rw [←landed_units hN j h] at ht
  rw [patch,mem_filter]
  refine ⟨mem_univ _,?_⟩
  unfold units at ht
  generalize a.1 = t at ht
  cases t
  · exact ht
  exact ⟨ht.2.2.1,ht.2.2.2,ht.1,ht.2.1⟩

structure Lay (B : RealBox (Site m)) (x : Cell) (b : Bool) (N : ℕ) (d τ : ℝ) : Prop where
  mass : ∀ i,B.mass i = τ
  stiff : B.K = stiffness d
  small : B.bonds ⊆ Grid.bonds m
  live : ∀ e ∈ Grid.bonds m,e.1 ∈ patch m b N x ∨ e.2 ∈ patch m b N x → e ∈ B.bonds

variable {B : RealBox (Site m)} {d τ q z bK : ℝ} {e : Tiles N ≃ Subtype I}

def assemble (hN : 0<N) (hr : Roomy s x)
    (he : ∀j,node (e j).val = landing j x a b) : Zone m b N x a where
  I := I
  U := univ.map (face e 0)
  V := univ.map (face e 12)
  row i hi := by
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    have h := congrArg Subtype.val hj
    change (e j).val=i at h
    rw [←h,landed_units hN j (he j)]
    have ht := hr.rotated a.1
    unfold Roomy at ht
    dsimp [Cordon.level,base]
    split <;> omega
  first i hi := by
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    refine ⟨near hr hN _ (he (0,j)),?_⟩
    change (units a.1 b N (e (0,j)).val).1+6 = _
    rw [landed_units hN _ (he _)]
    have ht := (hr.rotated a.1).1
    simp [base]
    omega
  last i hi := by
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    refine ⟨near hr hN _ (he (12,j)),?_⟩
    change (units a.1 b N (e (12,j)).val).1 = _
    rw [landed_units hN _ (he _)]
    have ht := (hr.rotated a.1).1
    simp [base]
    omega

theorem make {B : RealBox (Site (Cross.side (s*N)))}
    (hr : Roomy s x) (a : Dir) (h : B.Grounded) (hm : Lay B x b N d τ)
    (hA : ∀ i,B.activity i = act d z bK (mesh N))
    (hd : 0 < d) (hdq : d < q) (hq : q < 1)
    (ht : 0 < τ) (hs : τ ≤ (mesh N)^2) (hn : 8≤N) :
    ∃ Z : Zone (Cross.side (s*N)) b N x a,
       Z.Budget B (area N (scale d)) (loss d) ((pay d bK q z)^2) := by
  have hN : 0 < N := by omega
  obtain ⟨J,E,he,hj⟩ := placed hN hr a b
  let Z := assemble hN hr he
  have hu (i) (hi : J i) : i ∈ patch _ b N x := by
    obtain ⟨j,hj⟩ := E.surjective ⟨i,hi⟩
    have hv : (E j).val = i := congrArg Subtype.val hj
    rw [←hv]
    exact near hr hN _ (he _)
  have hh : Active B J d τ := ⟨hm.mass,hm.stiff,hm.small,fun u h' hw=>hm.live _ h'
      (hw.imp (hu u.1) (hu u.2)),hj⟩
  refine ⟨Z,budget Z E h (hh.model E a.1 b (origin N x a) he) ?_ hA hd hdq hq ht hs hn⟩
  intro u
  exact congrArg₂ (· * ·) (sum_face E 0 u) (sum_face E 12 u)
end Debye.Tube
