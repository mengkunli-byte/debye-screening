import DBLiftExchange
import DBAnimal

/-! Rectangles truncated by the physical boundary, and integer integration
of curl-free data by a row and a column. -/
open Finset
noncomputable section
namespace Debye.Lift
open Grid
variable {m : ℕ}

def cell (i : Site m) : Cross.Cell := (i.1.val,i.2.val)

def Near (l : ℕ) (x y : Cross.Cell) : Prop :=
  x.1 ≤ y.1+l ∧ y.1 ≤ x.1+l ∧ x.2 ≤ y.2+l ∧ y.2 ≤ x.2+l

structure Axis (m : ℕ) where
  lo : Fin m
  hi : Fin m
  ord : lo.val ≤ hi.val

def Axis.has (a : Axis m) (x : Fin m) := a.lo.val ≤ x.val ∧ x.val ≤ a.hi.val

lemma Axis.left (a : Axis m) : a.has a.lo := ⟨le_rfl,a.ord⟩
lemma Axis.right (a : Axis m) : a.has a.hi := ⟨a.ord,le_rfl⟩

lemma Axis.run (a : Axis m) (P : Fin m → Prop) (hl : P a.lo)
    (hs : ∀ x y, a.has x → a.has y → x.val+1 = y.val → P x → P y)
    (x : Fin m) (hx : a.has x) : P x := by
  suffices hu : ∀ n : ℕ, ∀ y : Fin m, y.val = n → a.has y → P y from hu _ x rfl hx
  intro n
  induction n with
  | zero =>
    intro y hy h
    unfold has at h
    exact (show a.lo = y from Fin.ext (by omega)) ▸ hl
  | succ n ih =>
    intro y hy h
    rcases eq_or_lt_of_le h.1 with hh|hh
    · exact (Fin.ext hh : a.lo = y) ▸ hl
    · let z : Fin m := ⟨n,by omega⟩
      have hz : a.has z := by
        unfold has at h ⊢
        dsimp only [z]
        omega
      exact hs z y hz h hy.symm (ih z rfl hz)

lemma Axis.constancy {α : Type*} (a : Axis m) (u : Fin m → α)
    (h : ∀ x y, a.has x → a.has y → x.val+1 = y.val → u y = u x)
    {x y : Fin m} (hx : a.has x) (hy : a.has y) : u x = u y := by
  have ht := a.run (fun z => u z = u a.lo) rfl
    (fun i j hi hj he hs => (h _ _ hi hj he).trans hs)
  exact (ht x hx).trans (ht y hy).symm

structure Rect (m : ℕ) where
  X : Axis m
  Y : Axis m

def Rect.has (D : Rect m) (x : Site m) := D.X.has x.1 ∧ D.Y.has x.2

instance (D : Rect m) (x : Site m) : Decidable (D.has x) := by
  unfold Rect.has Axis.has;infer_instance

def Rect.edges (D : Rect m) := (bonds m).filter fun e => D.has e.1 ∧ D.has e.2

lemma in_edges {D : Rect m} {e : Edge m} :
    e ∈ D.edges ↔ step e.1 e.2 ∧ D.has e.1 ∧ D.has e.2 := by simp [Rect.edges]

def interval (x : Fin m) (l : ℕ) : Axis m :=
  ⟨⟨x.val-l,by omega⟩,⟨min (x.val+l) (m-1),by omega⟩,by simp;omega⟩

def around (i : Site m) (l : ℕ) : Rect m := ⟨interval i.1 l, interval i.2 l⟩

lemma around_iff (i j : Site m) (l : ℕ) : (around i l).has j ↔ Near l (cell i) (cell j) := by
  simp only [around,Rect.has,Axis.has,Near,cell,interval]
  omega

lemma full (i j : Site m) : (around i m).has j := by
  rw [around_iff]
  unfold Near cell;dsimp;omega

lemma middle (i : Site m) (l : ℕ) : (around i l).has i := by
  rw [around_iff]; unfold Near;omega

lemma all_eq (i j : Site m) : around i m = around j m := by
  have h (x y : Fin m) : interval x m = interval y m := by
    simp only [interval]
    congr 1 <;> apply Fin.ext <;> dsimp <;> omega
  unfold around
  rw [h i.1 j.1,h i.2 j.2]

lemma all_edges (i : Site m) : (around i m).edges = bonds m := by
  ext e; rw [in_edges,mem_bonds];simp [full]

def bump (i : Fin m) : Fin m := if h : i.val+1 < m then ⟨i.val+1,h⟩ else i
lemma bump_eq {i j : Fin m} (h : i.val+1 = j.val) : bump i = j := by
  unfold bump;split
  · exact Fin.ext h
  · omega

def scan (a : Fin m → ℤ) (i : Fin m) := ∑ t ∈ univ.filter (fun t : Fin m => t.val < i.val), a t

lemma scan_step (a : Fin m → ℤ) {i j : Fin m} (h : i.val+1=j.val) :
    scan a j - scan a i = a i := by
  have hs : univ.filter (fun t : Fin m => t.val < j.val) =
      insert i (univ.filter (fun t : Fin m => t.val < i.val)) := by
    ext t
    simp only [mem_filter,mem_univ,true_and,mem_insert]
    omega
  unfold scan
  rw [hs,sum_insert (by simp),add_sub_cancel_right]

def col (f : Data m) (x y : Fin m) := scan (fun t => f ((x,t),(x,bump t))) y
def primitive (D : Rect m) (f : Data m) (i : Site m) :=
  scan (fun t => f ((t,D.Y.lo),(bump t,D.Y.lo))) i.1 + col f i.1 i.2 - col f i.1 D.Y.lo

lemma vert (D : Rect m) (f : Data m) {x y : Fin m} (i : Fin m) (h : x.val+1=y.val) :
    grad (primitive D f) ((i,x),(i,y)) = f ((i,x),(i,y)) := by
  simp only [grad,primitive,col]
  have hs := scan_step (fun t => f ((i,t),(i,bump t))) h
  rw [bump_eq h] at hs
  omega

def Flat (D : Rect m) (f : Data m) :=
  ∀ x x' y y', D.X.has x → D.X.has x' → D.Y.has y → D.Y.has y' →
    x.val+1=x'.val → y.val+1=y'.val →
      f ((x,y),(x',y)) + f ((x',y),(x',y')) =
      f ((x,y),(x,y')) + f ((x,y'),(x',y'))

lemma horizontal {D : Rect m} {f : Data m} (hf : Flat D f)
    {x y : Fin m} (hx : D.X.has x) (hy : D.X.has y)
    (h : x.val+1=y.val) {z : Fin m} (hz : D.Y.has z) :
    grad (primitive D f) ((x,z),(y,z)) = f ((x,z),(y,z)) := by
  refine D.Y.run (fun u => grad (primitive D f) ((x,u),(y,u)) = f ((x,u),(y,u))) ?_ ?_ z hz
  · simp only [grad,primitive,add_sub_cancel_right]
    have hs := scan_step (fun t => f ((t,D.Y.lo),(bump t,D.Y.lo))) h
    rw [bump_eq h] at hs
    exact hs
  · intro a b ha hb he hu
    have h₁ := vert D f x he
    have h₂ := vert D f y he
    have h₃ := hf _ _ _ _ hx hy ha hb h he
    simp only [grad] at h₁ h₂ hu ⊢
    omega

lemma Flat.read {D : Rect m} {f : Data m} (hf : Flat D f)
    {e : Edge m} (he : e ∈ D.edges) : grad (primitive D f) e = f e := by
  obtain ⟨⟨x,y⟩,u,v⟩ := e
  obtain ⟨hs,hx,hy⟩ := in_edges.mp he
  rcases hs with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · obtain rfl : y=v := Fin.ext h₂
    exact horizontal hf hx.1 hy.1 h₁ hx.2
  · obtain rfl : x=u := Fin.ext h₁
    exact vert D f x h₂

lemma Flat.potential {D : Rect m} {f : Data m} (hf : Flat D f) :
    Potential D.edges f := ⟨primitive D f,fun _ he => hf.read he⟩

end Debye.Lift
