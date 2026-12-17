import DBCorridor

noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace Debye.Cross.Cordon
open RealBox Grid Transverse

variable {m N n l : ℕ} {b a : Bool} {S : Finset (Site m × Site m)}
    {x y : Cell} {w v : ℕ → Site m} {i j : Site m}

lemma follow {ι : Type} {u : ℕ → ι} {T : Finset (ι × ι)} {k : ℕ}
    (hw : Chain T u n) (hk : k ≤ n) : contact (u 0) (u k) T :=
  fun _ hs hi => hw.along hs hi k hk

lemma back {ι : Type} {T : Finset (ι × ι)} {i j : ι} (h : contact i j T) : contact j i T := by
  intro I hI hj
  by_contra hi
  exact (h (fun k => ¬ I k) (fun e he => not_congr (hI e he)) hi) hj

lemma along {ι : Type} {T : Finset (ι × ι)} {i j k : ι}
    (ha : contact i j T) (hb : contact j k T) : contact i k T :=
  fun I hs hi => hb I hs (ha I hs hi)

lemma side_rule {i i' j : Site m} {t : Bool}
    (h₀ : units a b N i = rotate a x)
    (h₁ : away t (rotate a x) (units a b N i'))
    (h₂ : level t (rotate a x) (units a b N j)) :
    Y (axes a b j) (axes a b i) = (if t then 0 else 1) ∧
    Y (axes a b j) (axes a b i') = (if t then 1 else 0) := by
  unfold Y Transverse.side
  cases t <;> simp only [away,level,Bool.false_eq_true,ite_true,ite_false] at *
  · rw [ite_eq_left (LT₂ (b:=b) (N:=N) (a:=a) (i:=j) (j:=i) (by rw [h₀]; omega)),
      ite_eq_right (LT₂ (b:=b) (N:=N) (a:=a) (i:=i') (j:=j) (by omega)).not_gt]
    exact ⟨rfl,rfl⟩
  · rw [ite_eq_right (LT₂ (b:=b) (N:=N) (a:=a) (i:=i) (j:=j)
      (by rw [h₀]; omega)).not_gt,
      ite_eq_left (LT₂ (b:=b) (N:=N) (a:=a) (i:=j) (j:=i') (by omega))]
    exact ⟨rfl,rfl⟩

lemma spans.meets {d : Dir}
    (hs : spans b N x d S i j) (hw : Chain S w l)
    (he : ∀ k < l, Edge (lattice (w k)) (lattice (w (k+1))))
    (h₀ : project b N (w 0) = x)
    (h₁ : away d.2 (rotate d.1 x) (units d.1 b N (w l)))
    (h₂ : ∀ k ≤ l, localTo 5 (rotate d.1 x) (units d.1 b N (w k))) :
    contact (w 0) i S ∧ contact (w 0) j S := by
  obtain ⟨v,n,rfl,rfl,hv,hv',hi,hj,hz⟩ := hs
  let u := axes (m:=m) d.1 b
  have hx k (hk : k ≤ l) : X (u (v 0)) (u (w k)) = 1 ∧ X (u (v n)) (u (w k)) = 0 := by
    have hb := h₂ k hk
    unfold localTo at hb
    unfold X Transverse.side u
    exact ⟨ite_eq_left (LT₁ (b:=b) (N:=N) (a:=d.1) (by omega)),
      ite_eq_right (LT₁ (b:=b) (N:=N) (a:=d.1) (i:=w k) (j:=v n) (by omega)).not_gt⟩
  have hh : units d.1 b N (w 0) = rotate d.1 x := congrArg (rotate d.1) h₀
  obtain ⟨k,hk,q,hq,eq⟩ := meet (w:=u ∘ v) (v:=u ∘ w)
    (fun i h => axes_edge _ _ (hv' i h)) (fun j h => axes_edge _ _ (he j h))
    hx (fun i h => side_rule hh h₁ (hz i h)) (by decide) (by cases d.2 <;> decide)
  have eq' : v k = w q := axes_inj d.1 b eq
  have hfk := follow hv hk
  rw [eq'] at hfk
  have hstart := along (follow hw hq) (back hfk)
  exact ⟨hstart,along hstart (follow hv le_rfl)⟩

def bridge (b : Bool) (N : ℕ) (x y : Cell) (S : Finset (Site m × Site m)) : Prop :=
  connected (projectFlag b N x) (projectFlag b N y) (S ∩ Grid.bonds m)

lemma bridge.mono {S' : Finset (Site m × Site m)} (hs : S ⊆ S')
    (h : bridge b N x y S) : bridge b N x y S' := by
  rintro ⟨I,hI,hh⟩
  exact h ⟨I,fun e he => hI e (mem_inter.mpr
    ⟨hs (mem_inter.mp he).1,(mem_inter.mp he).2⟩),hh⟩

lemma bridge.rev (h : bridge b N x y S) : bridge b N y x S := by
  rintro ⟨I,hI,h₁,h₂⟩
  exact h ⟨fun i => ¬ I i,fun e he => not_congr (hI e he),
    fun i hi => h₂ i (not_not.mp hi),h₁⟩


def Captures (b : Bool) (N : ℕ) (x : Cell) (S : Finset (Site m × Site m)) (i : Site m) :=
  ∃ d : Dir, ∀ u v, spans b N x d S u v → contact i u S ∧ contact i v S

lemma captures (hw : Chain (S ∩ Grid.bonds m) w l)
    (h₀ : project b N (w 0) = x) (hN : 0 < N)
    (hf : ¬localTo 4 x (project b N (w l))) :
    Captures b N x S (w 0) := by
  have hss : S ∩ Grid.bonds m ⊆ Grid.bonds m := inter_subset_right
  obtain ⟨k,hk,d,hd,hj⟩ := exit (project_walk hN hss hw) h₀ hf
  refine ⟨d,fun u v hh => hh.meets (w:=w) (l:=k) ?_ ?_ h₀ hd hj⟩
  · exact fun i hi => (hw i (hi.trans_le hk)).imp
      (fun h => (mem_inter.mp h).1) (fun h => (mem_inter.mp h).1)
  · exact fun i hi => chain_walk hss hw i (hi.trans_le hk)

theorem bridge.paired (hc : bridge b N x y S) (hN : 0 < N)
    (hf : ¬localTo 4 x y) :
    ∃ i : Site m, Captures b N x S i ∧ Captures b N y S i := by
  obtain ⟨w,l,ha,hw,hb⟩ := (connected_iff_chain _ _ _).mp hc
  have h₀ : project b N (w 0) = x := by
    by_contra hu; exact ha (ite_eq_right hu)
  have he : project b N (w l) = y := by
    by_contra hu; exact hb (ite_eq_right hu)
  have h₁ : Chain S w l := fun i hi => (hw i hi).imp
    (fun h => (mem_inter.mp h).1) (fun h => (mem_inter.mp h).1)
  let v := fun i => w (l-i)
  have hv : Chain (S ∩ Grid.bonds m) v l := by
    intro i hi
    have ht := (hw (l-(i+1)) (by omega)).rev
    rw [show l-(i+1)+1=l-i by omega] at ht
    exact ht
  refine ⟨w 0,captures hw h₀ hN (by rw [he]; exact hf),?_⟩
  have h₂ : project b N (v 0) = y := by simp [v,he]
  have h₃ : ¬localTo 4 y (project b N (v l)) := by
    simp only [v,Nat.sub_self,h₀]
    unfold localTo at *
    omega
  obtain ⟨d,hd⟩ := captures hv h₂ hN h₃
  have hz : contact (w 0) (v 0) S := follow h₁ le_rfl
  exact ⟨d,fun u v h => ⟨along hz (hd u v h).1,along hz (hd u v h).2⟩⟩

end Debye.Cross.Cordon
