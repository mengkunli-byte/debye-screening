import DBGrid
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Algebra.Order.Group.PiLex

/-! Integer discrepancy minimization. The primary objective is the
unweighted l1 error. An ambient lexicographic order on the integer
residuals breaks ties consistently under restriction and exchange.
No random perturbation of the observations is needed. -/
open Finset
noncomputable section
namespace Debye.Lift
open Grid
variable {m : ℕ}
abbrev Edge (m : ℕ) := Site m × Site m
abbrev Data (m : ℕ) := Edge m → ℤ
abbrev Pot (m : ℕ) := Site m → ℤ
def grad (p : Pot m) (e : Edge m) := p e.2 - p e.1
def mask (E : Finset (Edge m)) (f : Data m) (e : Edge m) :=
  if e ∈ E then f e else 0

def size (f : Data m) := ∑ e, (f e).natAbs

abbrev Score (m : ℕ) := Lex (Fin (Fintype.card (Edge m) + 1) → ℕ)

def vec (f : Data m) : Fin (Fintype.card (Edge m) + 1) → ℕ :=
  Fin.cons (size f) (fun i => Encodable.encode (f ((Fintype.equivFin _).symm i)))

def cost (f : Data m) : Score m := toLex (vec f)

lemma cost_inj : Function.Injective (cost (m:=m)) := by
  intro f g h
  funext e
  have hh := congrFun (show vec f = vec g from h) ((Fintype.equivFin _) e).succ
  simp only [vec,Fin.cons_succ,Equiv.symm_apply_apply] at hh
  exact Encodable.encode_injective hh

lemma size_mono {f g : Data m} (h : cost f ≤ cost g) : size f ≤ size g := by
  have hh := Pi.apply_le_of_toLex (x:=vec f) (y:=vec g) (i:=0) h (by intro i hi;exact (Fin.not_lt_zero i hi).elim)
  simpa only [vec,Fin.cons_zero] using hh

lemma exchange {f g u v : Data m}
    (h₁ : cost f ≤ cost u) (h₂ : cost g ≤ cost v)
    (h : ∀ e, (f e = u e ∧ g e = v e) ∨ (f e = v e ∧ g e = u e)) : f = u := by
  have hs (e : Edge m) (a : ℤ → ℕ) : a (f e) + a (g e) = a (u e) + a (v e) := by
    rcases h e with ⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;> simp [h₃,h₄,add_comm]
  have he : cost f + cost g = cost u + cost v := by
    change (vec f + vec g) = vec u + vec v
    funext i
    induction i using Fin.cases with
    | zero =>
      simp only [Pi.add_apply,vec,Fin.cons_zero,size,← sum_add_distrib]
      exact sum_congr rfl fun e _ => hs e _
    | succ i =>
      simp only [Pi.add_apply,vec,Fin.cons_succ]
      exact hs _ _
  apply cost_inj
  exact le_antisymm h₁ (not_lt.mp fun hl => (add_lt_add_of_lt_of_le hl h₂).ne he)

def residual (E : Finset (Edge m)) (d : Data m) (p : Pot m) :=
  mask E (grad p - d)

lemma optimizer (E : Finset (Edge m)) (d : Data m) :
    ∃ p, ∀ q, cost (residual E d p) ≤ cost (residual E d q) := by
  let S := Set.range (fun p => cost (residual E d p))
  obtain ⟨_,⟨p,rfl⟩,hp⟩ := wellFounded_lt.has_min S ⟨_,0,rfl⟩
  exact ⟨p,fun q => not_lt.mp (hp _ ⟨q,rfl⟩)⟩

def opt (E : Finset (Edge m)) (d : Data m) := (optimizer E d).choose

lemma minimum (E : Finset (Edge m)) (d : Data m) (p : Pot m) :
    cost (residual E d (opt E d)) ≤ cost (residual E d p) :=
  (optimizer E d).choose_spec p

def best (E : Finset (Edge m)) (d : Data m) := mask E (grad (opt E d))

lemma best_in {E : Finset (Edge m)} {e : Edge m} (he : e ∈ E) (d : Data m) :
    best E d e = grad (opt E d) e := by simp [best,mask,he]

lemma best_out {E : Finset (Edge m)} {e : Edge m} (he : e ∉ E) (d : Data m) :
    best E d e = 0 := by simp [best,mask,he]

lemma shift (E : Finset (Edge m)) (d d' : Data m) (p : Pot m)
    (hp : ∀ e ∈ E, d' e = d e - grad p e) :
    ∀ e ∈ E, best E d' e = best E d e - grad p e := by
  have h (q : Pot m) : residual E d' (q-p) = residual E d q := by
    funext e
    by_cases he : e ∈ E
    · simp only [residual,mask,he,ite_true,Pi.sub_apply,hp e he,grad]
      ring
    · simp [residual,mask,he]
  have h₁ := minimum E d' (opt E d - p)
  rw [h] at h₁
  have h₂ := minimum E d (opt E d' + p)
  rw [← h (opt E d' + p),add_sub_cancel_right] at h₂
  have hh := cost_inj (le_antisymm h₁ h₂)
  intro e he
  have hs := congrFun hh e
  simp only [residual,mask,he,ite_true,Pi.sub_apply,hp e he] at hs
  rw [best_in he,best_in he]
  omega

lemma local_eq (E : Finset (Edge m)) (d d' : Data m) (h : ∀ e ∈ E,d e = d' e) :
    best E d = best E d' := by
  funext e
  by_cases he : e ∈ E
  · simpa only [grad,Pi.zero_apply,sub_zero] using shift E d' d 0
      (fun a ha => by simp [grad,h a ha]) e he
  · rw [best_out he,best_out he]

end Debye.Lift
