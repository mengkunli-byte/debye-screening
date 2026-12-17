import DBPavement

/-! Bounded multiplicity of the coarse assignment, including all wall sites. -/
open Finset
noncomputable section
namespace Debye.Grid.Pavement
variable {m L n k : ℕ} (P : Pavement m L n k)

def bundle (v : Heights n) (i : Site k) : ℝ := ∑ j, if P.rep j = i then v j else 0

lemma bundle_sum (v : Heights n) : ∑ i,P.bundle v i = ∑ j,v j := by
  simp_rw [bundle,←sum_filter]
  exact sum_fiberwise _ _ _

lemma bundle_eval (v : Heights n) (F : Heights k) :
    ∑ i,P.bundle v i * F i = ∑ j,v j * F (P.rep j) := by
  simp_rw [bundle,←sum_filter,sum_mul]
  rw [←sum_fiberwise univ P.rep (fun j => v j * F (P.rep j))]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]

lemma fibre_count (hL : 0 < L) (i : Site k) :
    (univ.filter fun j => P.rep j = i).card ≤ (21*L)^2 := by
  have hh : (univ.filter fun j => P.rep j = i) ⊆ univ.map (spanSlot (10*L) (P.p i)) := by
    intro j hj
    have hs := P.close j
    rw [(mem_filter.mp hj).2,shell_comm] at hs
    obtain ⟨x,hx⟩ := span_member _ _ hs
    exact mem_map.mpr ⟨x,mem_univ _,hx⟩
  refine (card_le_card hh).trans ?_
  rw [card_map,card_univ,site_card]
  exact Nat.pow_le_pow_left (by unfold spanSide; omega) _

lemma bundle_sq (hL : 0 < L) (v : Heights n) :
    ∑ i,(P.bundle v i)^2 ≤ (21*(L:ℝ))^2 * ∑ j,(v j)^2 := by
  simp_rw [bundle,←sum_filter]
  rw [←sum_fiberwise univ P.rep (fun j => (v j)^2),mul_sum]
  refine sum_le_sum fun i _ => (sum_range_cs _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast P.fibre_count hL i)
    (sum_nonneg fun _ _ => sq_nonneg _)

private lemma offset_step (m L a b : ℕ) :
    Nat.dist (L + m*a+m) (L+m*b+m) = m * Nat.dist a b := by
  rw [Nat.dist_add_add_right,Nat.dist_add_add_left]
  unfold Nat.dist
  rw [Nat.mul_add,Nat.mul_sub,Nat.mul_sub]

private lemma axis_near (hm : 0 < m) (hL : 4*m ≤ L)
    (hk : 0 < k) (hr : n < m*(k+1)+2*L) (x : Fin n) :
    Nat.dist x.val (L+m*min (x.val/m) (k-1)+m) ≤ 10*L := by
  have ha := Nat.lt_mul_div_succ x.val hm
  have hb := Nat.mul_div_le x.val m
  have he := Nat.mul_le_mul_left m (min_le_left (x.val/m) (k-1))
  rw [Nat.mul_add,mul_one] at hr ha
  unfold Nat.dist
  rcases le_total (x.val/m) (k-1) with h|h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h,Nat.mul_sub,mul_one]
    rw [min_eq_right h,Nat.mul_sub,mul_one] at he
    omega
theorem exist (hm : 0 < m) (hL : 4*m ≤ L) :
    ∃ N:ℕ, ∀ n≥N, ∃ k:ℕ, Nonempty (Pavement m L n k) := by
  refine ⟨2*L+m,fun n hn => ?_⟩
  let k := (n-2*L)/m
  have hlo : m*k ≤ n-2*L := Nat.mul_div_le _ _
  have hhi : n-2*L < m*(k+1) := Nat.lt_mul_div_succ _ hm
  have hk : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_add,mul_one] at hhi
    omega
  have hb (x : Fin k) : L + m*x.val + L + m ≤ n := by
    have hu := Nat.mul_le_mul_left m x.isLt
    rw [Nat.mul_succ] at hu
    omega
  let q (i : Site k) : Site n :=
    (⟨L+m*i.1.val,by have := hb i.1;omega⟩,⟨L+m*i.2.val,by have := hb i.2;omega⟩)
  let p (i : Site k) : Site n :=
    (⟨L+m*i.1.val+m,by have := hb i.1;omega⟩,⟨L+m*i.2.val+m,by have := hb i.2;omega⟩)
  let T (i : Site k) : Site (4*m) ↪ Site n :=
    ⟨fun j => (⟨L+m*i.1.val+j.1.val,by have := hb i.1;omega⟩,
      ⟨L+m*i.2.val+j.2.val,by have := hb i.2;omega⟩),
      by intro a b he;simpa [Prod.ext_iff,Fin.ext_iff] using he⟩
  let r (x:Fin n) : Fin k := ⟨min (x.val/m) (k-1),by omega⟩
  let a (e:Site k × Site k) : Bool := decide (e.1.1.val+1=e.2.1.val)
  have hs (i j : Site k) : shellIdx (p i) (p j) = m*shellIdx i j := by
    simp only [shellIdx,p,offset_step]
    exact (mul_max_of_nonneg _ _ (Nat.zero_le m)).symm
  refine ⟨k,⟨⟨q,p,T,a,(fun j => (r j.1,r j.2)),fun _ _ => ⟨rfl,rfl⟩,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · intro i j hj
    have h1 := hb i.1
    have h2 := hb i.2
    simp only [q,shellIdx,Nat.dist]
    unfold groundedEnds at hj
    split_ifs at hj <;> omega
  · intro i j
    change max (Nat.dist (L+m*i.1.val+m) (L+m*i.1.val+j.1.val))
      (Nat.dist (L+m*i.2.val+m) (L+m*i.2.val+j.2.val)) ≤ 3*m
    unfold Nat.dist
    omega
  · intro e he
    rw [mem_bonds,step] at he
    rw [hs,show shellIdx e.1 e.2 = 1 from by unfold shellIdx Nat.dist;omega,mul_one]
  · exact fun l _ => regular_centres p hm (fun i j => (hs i j).ge) l
  · intro e he j
    rw [mem_bonds,step] at he
    have hxy (u v : Fin k) (hh : u.val + 1 = v.val) : m*v.val=m*u.val+m := by
      rw [←hh,Nat.mul_succ]
    have he' : ∀i j,(T i j).1.val=L+m*i.1.val+j.1.val ∧
            (T i j).2.val=L+m*i.2.val+j.2.val := fun _ _ => ⟨rfl,rfl⟩
    rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · have ha : a e = true := decide_eq_true h₁
      simp only [Prod.ext_iff,Fin.ext_iff,(fun i j => (he' i j).1),
        (fun i j => (he' i j).2),ha,tile_x,tile_y,Bool.not_true,ite_true,
        Bool.false_eq_true,ite_false,hxy _ _ h₁,h₂]
      constructor <;> first | trivial | ring
    · have ha : a e = false := decide_eq_false (by omega)
      simp only [Prod.ext_iff,Fin.ext_iff,(fun i j => (he' i j).1),
        (fun i j => (he' i j).2),ha,tile_x,tile_y,Bool.not_false,ite_true,
        Bool.false_eq_true,ite_false,hxy _ _ h₂,h₁]
      constructor <;> first | trivial | ring
  · intro i
    have hrr : n < m*(k+1)+2*L := by omega
    exact max_le (axis_near hm hL hk hrr i.1) (axis_near hm hL hk hrr i.2)
end Debye.Grid.Pavement
