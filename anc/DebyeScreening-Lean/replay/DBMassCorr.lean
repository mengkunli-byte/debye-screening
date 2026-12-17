import DBMassFilter
import DBMassEnergy

/-! The correction in the Ward trace is a *smoothed* quadratic form.
Bound it termwise by Gaussian domination, then use its exact trace. -/
noncomputable section
open MeasureTheory Real Finset
namespace Debye.Mass
open RealBox Grid
variable {n : ℕ} {d h t a : ℝ} {μ ν : Measure (Heights n)}

def var (μ : Measure (Heights n)) (v : Heights n) :=
  ∫ x, fieldSum v x^2 ∂μ
def Sq (μ : Measure (Heights n)) (v : Heights n) :=
  Integrable (fun x => fieldSum v x^2) μ

def gain (n : ℕ) (d h : ℝ) := ∑ i : Site n,∑ j,(G d h i j)^2

lemma sq_of_box (B : RealBox (Site n)) (hg : B.Grounded) (v : Heights n) :
    Sq B.law v := (fieldSum_mem v (B.coord_L2 hg)).integrable_sq

lemma var_order (hd : 0 < d) (ht : 0 < t) (ha : 0 ≤ a) (u : Heights n) :
    var (box n d a t .N).law u ≤ var (auxBox n d t).law u :=
  loss_order hd ht le_rfl (a:=fun _ => 0) (b:=fun _ => a)
    (fun _ => le_rfl) (fun _ => ha) u square_ok

lemma smoothed_cost (H : ∀v,Sq μ v) (d h t : ℝ) :
    Integrable (fun x => (auxBox n d t).q (Y d h x)) μ ∧
    (∫ x,(auxBox n d t).q (Y d h x) ∂μ) =
      (∑ i,t * var μ (G d h i)) +
      ∑ e ∈ bonds n,stiffness d * var μ (G d h e.1-G d h e.2) := by
  have he (x : Heights n) (e : Site n × Site n) :
      Y d h x e.1 - Y d h x e.2 = fieldSum (G d h e.1-G d h e.2) x := by
    simp [fieldSum,Y,Pi.sub_apply,sub_mul,sum_sub_distrib]
  have h1 i : Integrable (fun x : Heights n => t*(Y d h x i)^2) μ := (H _).const_mul _
  have h2 (e : Site n × Site n) : Integrable (fun x : Heights n =>
      stiffness d * (fieldSum (G d h e.1-G d h e.2) x)^2) μ := (H _).const_mul _
  have hx := integrable_finsetSum univ fun i _ => h1 i
  have hy := integrable_finsetSum (bonds n) fun e _ => h2 e
  simp only [auxBox,box,q,reduceCtorEq,ite_false,add_zero,he]
  refine ⟨hx.add hy,?_⟩
  rw [integral_add hx hy,integral_finsetSum _ (fun i _ => h1 i),integral_finsetSum _ (fun i _ => h2 i)]
  simp only [integral_const_mul,Y,var]

lemma shield_order (hd : 0 < d) (ht : 0 < t) (ha : 0 ≤ a) (h : ℝ) (n : ℕ) :
    (∫ x,(auxBox n d t).q (Y d h x) ∂(box n d a t .N).law) ≤
      ∫ x,(auxBox n d t).q (Y d h x) ∂(auxBox n d t).law := by
  rw [(smoothed_cost (sq_of_box _ (grounded _ _ _ _ _ hd ht.le (Or.inr ht))) _ _ _).2,
      (smoothed_cost (sq_of_box _ (aux_ground hd ht)) _ _ _).2]
  refine add_le_add (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (var_order hd ht ha _) ht.le)
    (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (var_order hd ht ha _) ?_)
  unfold stiffness; positivity

lemma shield_bare (hd : 0 < d) (ht : 0 < t) (hh : 0 < h) (n : ℕ) :
    (∫ x,(auxBox n d t).q (Y d h x) ∂(auxBox n d t).law) = gain n d h := by
  have hg : (auxBox n d t).Grounded := aux_ground hd ht
  have hi (i : Site n) : Integrable (fun x => Y d h x i * J d h t x i)
      (auxBox n d t).law :=
    (fieldSum_mem _ (RealBox.coord_L2 _ hg)).integrable_mul (polar_mem _ hg _)
  simp_rw [←mixed_polar hd hh]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply sum_congr rfl
  intro i _
  have he := bilinear _ hg (fun _ => rfl) (G d h i) (RealBox.source (G d h i))
  simpa only [source_apply,sq] using! he

def trace (μ : Measure (Heights n)) (d h t : ℝ) :=
  ∑ i : Site n, ∫ x,J d h t x i^2 ∂μ

lemma trace_cost (B : RealBox (Site n)) (hg : B.Grounded) (d h s : ℝ) :
    Integrable (fun x => ∑ i,J d h s x i ^ 2) B.law ∧
      (∫ x,∑ i,J d h s x i^2 ∂B.law) = trace B.law d h s := by
  have hi (i : Site n) : Integrable (fun x => J d h s x i^2) B.law :=
    (dual_mem B hg ((auxBox n d s).action (G d h i))).integrable_sq
  exact ⟨integrable_finsetSum _ (fun i _ => hi i),integral_finsetSum _ (fun i _ => hi i)⟩

lemma drop_integral (hd : 0 < d) (ht : 0 < t) (hh : 0 < h) (a : ℝ) (n : ℕ) :
    trace (box n d a t .N).law d h 0 ≤ trace (box n d a t .N).law d h t := by
  have hg := grounded n d a t .N hd ht.le (Or.inr ht)
  obtain ⟨hi,he⟩ := trace_cost _ hg d h 0
  obtain ⟨hj,hf⟩ := trace_cost _ hg d h t
  rw [←he,←hf]
  exact integral_mono hi hj (polar_drop hd hh ht.le)

lemma upper_integral (hd : 0 < d) (ht : 0 < t) (hh : 0 < h) (ha : 0 ≤ a) (n : ℕ) :
    trace (box n d a t .N).law d h t ≤ trace (box n d a t .N).law d h 0 +
      2*t*gain n d h := by
  have hg := grounded n d a t .N hd ht.le (Or.inr ht)
  obtain ⟨hi,he⟩ := trace_cost _ hg d h 0
  obtain ⟨hj,hf⟩ := trace_cost _ hg d h t
  have hk := (smoothed_cost (sq_of_box _ hg) d h t).1
  rw [←he,←hf]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((shield_order hd ht ha h n).trans_eq (shield_bare hd ht hh n)) (by positivity)))
  rw [←integral_const_mul,←integral_add hi (hk.const_mul _)]
  exact integral_mono hj (hi.add (hk.const_mul _)) (polar_upper hd hh t)

end Debye.Mass
