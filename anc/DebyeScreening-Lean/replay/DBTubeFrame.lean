import DBTubeLocal
import DBTubeBudget
/-! Exact placement of a tube in a rotated cell. No identification
of sites that merely happen to be close is made. -/
open Finset
open scoped Classical
noncomputable section
namespace Debye.Tube
open Grid Grid.Poisson Cross Cross.Cordon

variable {N s : ℕ} {a : Dir} {b : Bool} {x : Cell}

def Roomy (s : ℕ) (x : Cell) :=
  8 ≤ x.1 ∧ x.1+8 ≤ 48*s ∧ 8 ≤ x.2 ∧ x.2+8 ≤ 48*s

lemma Roomy.rotated (h : Roomy s x) (a : Bool) : Roomy s (rotate a x) := by
  cases a
  · exact h
  exact ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩

def base (x : Cell) (a : Dir) :=
  let z := rotate a.1 x
  (z.1-6,if a.2 then z.2+3 else z.2-3)

lemma base_ok (h : Roomy s x) (a : Dir) :
    1 ≤ (base x a).1 ∧ (base x a).1 + 13 ≤ 48*s ∧
    1 ≤ (base x a).2 ∧ (base x a).2 + 1 ≤ 48*s := by
  have ht := h.rotated a.1
  unfold Roomy at ht
  dsimp only [base]
  split <;> omega

def origin (N : ℕ) (x : Cell) (a : Dir) : Point :=
  ((↑(base x a).1:ℤ)*N-1,(↑(base x a).2:ℤ)*N-1)

def landing (j : Tiles N) (x : Cell) (a : Dir) (b : Bool) :=
  shift b a.1 (origin N x a) (pt j)

lemma partial_space (hN : 0<N) {r c : ℕ} (hc : 1 ≤ c) (hc' : c+r ≤ 48*s)
    {z : ℤ} (hz : 1 ≤ z) (hz' : z ≤ (r:ℤ)*N) :
    0 < (c:ℤ)*N-1+z ∧ (c:ℤ)*N-1+z < (48:ℤ)*(s*N) := by
  have hu : 1*(N:ℤ) ≤ c*N := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  have hv : ((c:ℤ)+r)*N ≤ 48*s*N :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (by positivity)
  rw [add_mul] at hv
  rw [←mul_assoc]
  omega

lemma landing_ok (hN : 0<N) (h : Roomy s x) (j : Tiles N) (a : Dir) (b : Bool) :
    0 < (landing j x a b).1 ∧ (landing j x a b).1 < 48*(s*N:ℕ) ∧
    0 < (landing j x a b).2 ∧ (landing j x a b).2 < 48*(s*N:ℕ) := by
  obtain ⟨ha,hb,hc,hd⟩ := base_ok h a
  obtain ⟨hi,hj,hk,hl⟩ := pt_bounds j
  have hu := partial_space hN ha hb hi (by simpa using hj)
  have hv := partial_space hN hc hd hk (by simpa using hl)
  simp only [landing,shift]
  push_cast
  generalize he : a.1 = t
  cases b <;> cases t <;> simp [turn,origin] <;> tauto

lemma landed (hN : 0<N) (h : Roomy s x) (j : Tiles N) (a : Dir) (b : Bool) :
    ∃ i : Site (side (s*N)), node i = landing j x a b ∧ groundedEnds i = 0 := by
  obtain ⟨hp,hq,hr,hs⟩ := landing_ok hN h j a b
  rw [Cross.side]
  let z := landing j x a b
  change 0<z.1 at hp
  change z.1<48*(s*N:ℕ) at hq
  change 0<z.2 at hr
  change z.2<48*(s*N:ℕ) at hs
  refine ⟨(⟨z.1.toNat,by omega⟩,⟨z.2.toNat,by omega⟩),?_,?_⟩
  · exact Prod.ext (Int.toNat_of_nonneg hp.le) (Int.toNat_of_nonneg hr.le)
  simp only [groundedEnds]
  split_ifs <;> omega

lemma landed_units (hN : 0<N) (j : Tiles N) {m : ℕ} {i : Site m}
    (h : node i = landing j x a b) :
    units a.1 b N i = ((base x a).1+j.1.val, (base x a).2) := by
  have he : ((↑(axes a.1 b i).1:ℤ),(↑(axes a.1 b i).2:ℤ)) = origin N x a + pt j := by
    have h' := congrArg (fun p=>turn a.1 (turn b p)) h
    simp only [landing,shift,node] at h'
    generalize hw : a.1 = t at h' ⊢
    cases t <;> cases b <;> simpa [axes,rotate,lattice,turn] using h'
  have hx : (axes a.1 b i).1 = ((base x a).1+j.1.val)*N + j.2.1.val := by
    have hh := congrArg Prod.fst he
    simp only [origin,Prod.fst_add,pt] at hh
    rw [add_mul]
    exact_mod_cast (show ((axes a.1 b i).1:ℤ) =
      (base x a).1*(N:ℤ) + (j.1.val:ℤ)*N + j.2.1.val by omega)
  have hy : (axes a.1 b i).2 = (base x a).2*N + j.2.2.val := by
    have hh := congrArg Prod.snd he
    simp only [origin,Prod.snd_add,pt] at hh
    exact_mod_cast (show ((axes a.1 b i).2:ℤ) =
      (base x a).2*(N:ℤ) + j.2.2.val by omega)
  rw [axes_proj,hx,hy,mul_comm _ N,mul_comm (base x a).2 N,Nat.mul_add_div hN,Nat.mul_add_div hN,
    Nat.div_eq_of_lt j.2.1.isLt,Nat.div_eq_of_lt j.2.2.isLt,add_zero,add_zero]

lemma placed (hN : 0<N) (h : Roomy s x) (a : Dir) (b : Bool) :
    ∃ (I : Site (side (s*N)) → Prop) (e : Tiles N ≃ Subtype I),
      (∀j,node (e j).val = landing j x a b) ∧ ∀ i,I i → groundedEnds i = 0 := by
  choose v hv using fun j => landed hN h j a b
  have hi : Function.Injective v := by
    intro i j h'
    exact pt_inj (shift_inj b a.1 (origin N x a) <|
      (hv i).1.symm.trans ((congrArg node h').trans (hv j).1))
  refine ⟨Set.range v,Equiv.ofInjective v hi,fun j=>(hv j).1,?_⟩
  rintro _ ⟨j,rfl⟩
  exact (hv j).2
end Debye.Tube
