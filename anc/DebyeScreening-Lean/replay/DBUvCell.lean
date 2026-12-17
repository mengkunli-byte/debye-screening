import DBOnUniform
import DBLogTrial
import DBCircle

/-! # Respecting the contour support in a coarse mesh
The mesh below is an integration device only. Every point of the continuum
core has an actual cell. It gives a protective radius in the ambient plane,
not a radius in the coarse model. -/
open Real Finset MeasureTheory
noncomputable section
namespace Debye.Contour
open Grid Shell

structure Scale (Q : Square) (ε a : ℝ) (n : ℕ) : Prop where
  pos : 0 < ε
  step : ε ≤ a
  span : (n:ℝ)*a = 2*Q.radius
  lower : Q.radius ≤ (n:ℝ)*ε
  npos : 0 < n

variable {Q : Square} {ε a : ℝ} {n k : ℕ}

lemma Scale.apos (h : Scale Q ε a n) : 0 < a := h.pos.trans_le h.step

lemma choose_scale (he : 0 < ε) (hr : ε ≤ Q.radius) : ∃ a n, Scale Q ε a n := by
  let m := ⌊Q.radius / ε⌋₊
  let n := m+1
  have hn : 0 < (n:ℝ) := by unfold n; positivity
  have hm : (m:ℝ)*ε ≤ Q.radius := (le_div_iff₀ he).mp
    (Nat.floor_le (div_nonneg Q.pos.le he.le))
  have hm' : Q.radius < (n:ℝ)*ε := (div_lt_iff₀ he).mp (by
    simp only [n,m,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _)
  refine ⟨2*Q.radius/n,n,he,?_,by field_simp,hm'.le,Nat.succ_pos _⟩
  rw [le_div_iff₀ hn]
  simp only [n,Nat.cast_add,Nat.cast_one]
  linarith

def strip (o a : ℝ) (i : Fin n) := Set.Ico
    (o + ((i.val:ℝ) + 1/2 - (n:ℝ)/2)*a-a/2)
    (o + ((i.val:ℝ) + 1/2 - (n:ℝ)/2)*a+a/2)

lemma strip_iff (h : Scale Q ε a n) (o y : ℝ) (i : Fin n) :
    y ∈ strip o a i ↔
      (i.val:ℝ)*a ≤ y-o+Q.radius ∧ y-o+Q.radius < (i.val+1:ℝ)*a := by
  rw [strip, Set.mem_Ico]
  constructor <;> intro t <;> constructor <;> linarith [h.span,t.1,t.2]

lemma strip_cover (h : Scale Q ε a n) {y o : ℝ} (hy : |y-o| < Q.radius) :
    ∃ i : Fin n, y ∈ strip o a i := by
  obtain ⟨h1,h2⟩ := abs_lt.mp hy
  have ha := h.apos
  let t := (y-o+Q.radius)/a
  have hpos : 0 ≤ t := div_nonneg (by linarith) ha.le
  have hi : ⌊t⌋₊ < n := by
    rw [Nat.floor_lt hpos]
    exact (div_lt_iff₀ ha).mpr (by linarith [h.span])
  exact ⟨⟨_,hi⟩,(strip_iff h _ _ _).mpr
    ⟨(le_div_iff₀ ha).mp (Nat.floor_le hpos), (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one t)⟩⟩

lemma cell_cover (h : Scale Q ε a n) {y : Plane} (hy : y ∈ Q.core ε) :
    ∃ i : Site n, y ∈ cell Q.center a i := by
  have hm : ‖y - Q.center‖ < Q.radius := lt_of_le_of_lt (le_add_of_nonneg_right h.pos.le) hy
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff] at hm
  obtain ⟨i,hi⟩ := strip_cover h hm.1
  obtain ⟨j,hj⟩ := strip_cover h hm.2
  exact ⟨(i,j),hi,hj⟩

lemma strip_dist (h : Scale Q ε a n) {x y o : ℝ} {i j : Fin n}
    (hi : x ∈ strip o a i) (hj : y ∈ strip o a j) :
    (Nat.dist i.val j.val:ℝ)*a ≤ dist x y + a := by
  obtain ⟨h₁,h₂⟩ := (strip_iff h o x i).mp hi
  obtain ⟨h₃,h₄⟩ := (strip_iff h o y j).mp hj
  rw [Real.dist_eq]
  rcases le_total i.val j.val with hij|hji
  · rw [show Nat.dist i.val j.val = j.val-i.val by unfold Nat.dist; omega, Nat.cast_sub hij]
    linarith [neg_le_abs (x-y)]
  · rw [show Nat.dist i.val j.val = i.val-j.val by unfold Nat.dist; omega, Nat.cast_sub hji]
    linarith [le_abs_self (x-y)]

lemma cell_dist (h : Scale Q ε a n) {x y : Plane} {i j : Site n}
    (hi : x ∈ cell Q.center a i) (hj : y ∈ cell Q.center a j) :
    (radius i j:ℝ)*a ≤ dist x y + a := by
  rw [radius,xgap,ygap, Nat.cast_max, max_mul_of_nonneg _ _ h.apos.le,
    Prod.dist_eq]
  exact max_le ((strip_dist h (o:=Q.center.1) hi.1 hj.1).trans
    (add_le_add_left (le_max_left _ _) _)) ((strip_dist h (o:=Q.center.2) hi.2 hj.2).trans
    (add_le_add_left (le_max_right _ _) _))

lemma strip_edge (h : Scale Q ε a n) {x o : ℝ} {i : Fin n}
    (hi : x ∈ strip o a i) {v : ℕ} (hv : v ≤ min i.val (n-1-i.val)) :
    |x-o| + v*a ≤ Q.radius := by
  obtain ⟨h₁,h₂⟩ := (strip_iff h o x i).mp hi
  have hm : (v:ℝ)*a ≤ (i.val:ℝ)*a :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (le_min_iff.mp hv).1) h.apos.le
  have hu : ((v:ℝ)+1+i.val)*a ≤ (n:ℝ)*a :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show v+1+i.val≤n by omega)) h.apos.le
  rw [← le_sub_iff_add_le,abs_le]
  constructor <;> linarith [h.span]

lemma cell_edge (h : Scale Q ε a n) {x : Plane} {i : Site n}
    (hi : x ∈ cell Q.center a i) :
    dist x Q.center + (edgeDist i:ℝ)*a ≤ Q.radius := by
  rw [edgeDist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,← max_add_add_right]
  exact max_le (strip_edge h hi.1 (min_le_left _ _)) (strip_edge h hi.2 (min_le_right _ _))

variable {x : Fin k → Site n} {y : Fin k → Plane}

def reach (ε : ℝ) (x : Fin k → Site n) (i : Fin k) := (safe x i:ℝ)*ε

lemma reach_min (he : 0 < ε) (x : Fin k → Site n) (i : Fin k) :
    ε ≤ reach ε x i := by
  simpa [reach] using mul_le_mul_of_nonneg_right
    (show (1:ℝ) ≤ safe x i by exact_mod_cast safe_pos x i) he.le

lemma reach_small (h : Scale Q ε a n) {i : Fin k} (hi : 1 < safe x i) :
    reach ε x i ≤ (near x i:ℝ)*a := by
  apply mul_le_mul _ h.step h.pos.le (Nat.cast_nonneg _)
  exact_mod_cast (show safe x i ≤ near x i by have := safe_small hi; omega)

lemma reach_inside (h : Scale Q ε a n) (hy : ∀ i, y i ∈ cell Q.center a (x i))
    {i : Fin k} (hi : 1 < safe x i) :
    Metric.ball (y i) (reach ε x i) ⊆ Q.inside := by
  intro z hz
  rw [Metric.mem_ball] at hz
  change ‖z-Q.center‖ < _
  rw [← dist_eq_norm]
  have hw := mul_le_mul_of_nonneg_right
    (show (near x i:ℝ) ≤ edgeDist (x i) by exact_mod_cast near_wall x i) h.apos.le
  linarith [reach_small h hi, cell_edge h (hy i), dist_triangle z (y i) Q.center]

lemma reach_pair (h : Scale Q ε a n) (hy : ∀ i, y i ∈ cell Q.center a (x i))
    {i j : Fin k} (hij : i ≠ j) (hi : 1 < safe x i) :
    reach ε x i + reach ε x j ≤ dist (y i) (y j) := by
  have hi' := safe_small hi
  have hj' : 8*safe x j ≤ max 8 (near x j + 1) := by unfold safe; omega
  have h1 := near_pair x hij
  have h2 := near_pair x hij.symm
  rw [rad_symm] at h2
  have hm : (safe x i:ℝ)+safe x j+1 ≤ radius (x i) (x j) := by
    exact_mod_cast (show safe x i + safe x j + 1 ≤ radius (x i) (x j) by omega)
  have ht := mul_le_mul_of_nonneg_right hm h.apos.le
  have hu := mul_le_mul_of_nonneg_left h.step (show 0 ≤ (safe x i:ℝ)+safe x j by positivity)
  unfold reach
  linarith [cell_dist h (hy i) (hy j)]
end Debye.Contour
