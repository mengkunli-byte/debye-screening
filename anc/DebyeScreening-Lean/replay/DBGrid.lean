import DBFinite
import DBRatioLaw

/-!
# Concrete square mesh

A,t are already multiplied by the cell area. One unoriented copy of each
bond is used. A boundary site can have two or (when n=1) four grounded
neighbours. No claim of positive mass for a free massless zero mode.
-/
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid

abbrev Site (n : ℕ) := Fin n × Fin n
abbrev Heights (n : ℕ) := Site n → ℝ

variable {n : ℕ}

def step (i j : Site n) : Prop :=
  (i.1.val+1=j.1.val ∧ i.2.val=j.2.val) ∨
  (i.1.val=j.1.val ∧ i.2.val+1=j.2.val)

instance (i j : Site n) : Decidable (step i j) := by unfold step; infer_instance

def bonds (n : ℕ) := (univ : Finset (Site n × Site n)).filter fun e => step e.1 e.2

@[simp] lemma mem_bonds (e : Site n × Site n) :
    e ∈ bonds n ↔ step e.1 e.2 := by simp [bonds]

def groundedEnds (i : Site n) : ℕ :=
  (if i.1.val = 0 then 1 else 0) + (if i.1.val+1 = n then 1 else 0) +
  (if i.2.val = 0 then 1 else 0) + (if i.2.val+1 = n then 1 else 0)

def box (n : ℕ) (d A t : ℝ) (b : Wall) : RealBox (Site n) where
  bonds := bonds n
  K := stiffness d
  mass i := t + if b = .D then stiffness d * (groundedEnds i : ℝ) else 0
  activity _ := A

lemma reaches_wall (S : Set (Site n)) (hs : S.Nonempty)
    (h : ∀ e ∈ bonds n, e.1 ∈ S ↔ e.2 ∈ S) :
    ∃ i ∈ S, 0 < groundedEnds i := by
  classical
  obtain ⟨p,hp⟩ := hs
  obtain ⟨i,hi,hmin⟩ := exists_min_image (univ.filter fun x => x ∈ S)
    (fun x => x.1.val) ⟨p,by simp [hp]⟩
  have hi' := (mem_filter.mp hi).2
  have hz : i.1.val = 0 := by
    by_contra hn
    let j : Site n := (⟨i.1.val-1,by omega⟩,i.2)
    have hj : step j i := Or.inl ⟨by dsimp [j]; omega,rfl⟩
    have hu : j ∈ S := (h (j,i) ((mem_bonds _).mpr hj)).mpr hi'
    have hl := hmin j (by simp [hu])
    dsimp [j] at hl
    omega
  refine ⟨i,hi',?_⟩
  simp only [groundedEnds,hz,ite_true]
  omega

theorem grounded (n : ℕ) (d A t : ℝ) (b : Wall) (hd : 0 < d) (ht : 0 ≤ t)
    (hb : b = .D ∨ 0 < t) : (box n d A t b).Grounded := by
  have hk : 0 < stiffness d := by unfold stiffness; positivity
  refine ⟨hk,?_,?_⟩
  · intro i
    dsimp [box]
    split <;> positivity
  · intro S hs h
    obtain ⟨i,hi,hn⟩ := reaches_wall S hs h
    refine ⟨i,hi,?_⟩
    dsimp [box]
    rcases hb with rfl|hb
    · simp only [ite_true]
      positivity
    · split <;> positivity

theorem real_law (n : ℕ) (d A t : ℝ) (b : Wall) (hd : 0 < d) (ht : 0 ≤ t)
    (hb : b = .D ∨ 0 < t) :
    0 < (box n d A t b).Z ∧ IsProbabilityMeasure (box n d A t b).law ∧
      PosAssoc (box n d A t b).law ∧ ∀ i : Site n,
        MemLp (fun x => x i) 2 (box n d A t b).law := by
  have h := grounded n d A t b hd ht hb
  exact ⟨RealBox.Z_pos _ h,RealBox.prob _ h,RealBox.assoc _ h,RealBox.coord_L2 _ h⟩

def location (o : Plane) (a : ℝ) (i : Site n) : Plane :=
  (o.1 + ((i.1.val : ℝ) + 1/2 - (n:ℝ)/2)*a,
   o.2 + ((i.2.val : ℝ) + 1/2 - (n:ℝ)/2)*a)

def screen (o : Plane) (a : ℝ) (x : Heights n) : OS.Screen :=
  fun f => a^2 * ∑ i, x i * f.1 (location o a i)

/-- The point-mesh screen is used on smooth tests only. General measurable
vertex weights must instead be cell averaged, not sampled at cell centres. -/
theorem measurable_screen (o : Plane) (a : ℝ) :
    Measurable (screen (n := n) o a) := by
  apply Measurable.of_eval
  intro f
  unfold screen
  fun_prop

def order (q : Square) (N : ℕ) : ℕ := 2 * ⌊q.radius * (N:ℝ)⌋₊ + 1

end Debye.Grid
