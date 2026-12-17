import DBPairFK

/-! Mesh-uniform overlap estimates for the two patches in the sign identity. -/
open Finset
open scoped Classical
noncomputable section
namespace Debye.Cross.Cordon
open Grid

variable {m N : ℕ} {b : Bool} {x : Cell}

lemma near_count (I : Finset Cell) (x : Cell) (u : ℕ) :
    (I.filter (localTo u x)).card ≤ (2*u+1)^2 := by
  let A := fun j => Icc (j-u) (j+u)
  have ha (j : ℕ) : (A j).card ≤ 2*u+1 := by unfold A; rw [Nat.card_Icc]; omega
  have ht : I.filter (localTo u x) ⊆ A x.1 ×ˢ A x.2 := by
    intro y hy
    obtain ⟨p,q,r,s⟩ := (mem_filter.mp hy).2
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,q⟩,mem_Icc.mpr ⟨by omega,s⟩⟩
  apply le_trans (card_le_card ht)
  rw [card_product,sq]
  exact Nat.mul_le_mul (ha _) (ha _)

lemma overlap (I : Finset Cell) (i : Site m) :
    (I.filter (fun x => i ∈ patch m b N x)).card ≤ 169 := by
  refine le_trans (card_le_card (t:=I.filter (localTo 6 (project b N i))) ?_)
    (near_count I _ 6)
  intro x h
  obtain ⟨hx,hi⟩ := mem_filter.mp h
  obtain ⟨p,q,r,s⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨hx,q,p,s,r⟩

def run (x N : ℕ) := Ico ((x-6)*N) ((x+7)*N)

lemma run_bound (x N : ℕ) : (run x N).card ≤ 13*N := by
  have hx : x+7 ≤ x-6+13 := by omega
  have hu := Nat.mul_le_mul_right N hx
  rw [add_mul (x-6)] at hu
  rw [run,Nat.card_Ico]
  omega

lemma run_mem {x u : ℕ} (hN : 0 < N) (ha : x ≤ u/N+6) (hb : u/N ≤ x+6) :
    u ∈ run x N := by
  apply mem_Ico.mpr
  exact ⟨(Nat.le_div_iff_mul_le hN).mp (Nat.sub_le_iff_le_add.mpr ha),
    (Nat.div_lt_iff_lt_mul hN).mp (by omega)⟩

lemma patch_card (hN : 0 < N) (b : Bool) (x : Cell) :
    (patch m b N x).card ≤ 169*N^2 := by
  have ht : (patch m b N x).card ≤ (run x.1 N ×ˢ run x.2 N).card := by
    apply card_le_card_of_injOn (axes false b)
    · intro i hi
      have hh : localTo 6 x (units false b N i) := (mem_filter.mp hi).2
      rw [axes_proj] at hh
      exact mem_product.mpr ⟨run_mem hN hh.1 hh.2.1,run_mem hN hh.2.2.1 hh.2.2.2⟩
    · exact fun _ _ _ _ he => axes_inj _ _ he
  rw [card_product] at ht
  exact ht.trans ((Nat.mul_le_mul (run_bound _ _) (run_bound _ _)).trans (by ring_nf; omega))

def patches (m : ℕ) (b : Bool) (N : ℕ) (I : Finset Cell) :=
  I.biUnion (patch m b N)

lemma patches_card (hN : 0 < N) (b : Bool) (I : Finset Cell) :
    ((patches m b N I).card : ℝ) ≤ I.card * (169*(N:ℝ)^2) := by
  have h : (patches m b N I).card ≤ I.card*(169*N^2) := by
    refine le_trans card_biUnion_le ?_
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (s:=I)
      (g:=fun _ => 169*N^2) (fun i _ => patch_card (m:=m) hN b i)
  exact_mod_cast h

lemma overlap_sum (b : Bool) (N : ℕ) (I : Finset Cell) (f : Site m → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    (∑ x ∈ I, ∑ i ∈ patch m b N x, f i) ≤ 169 * ∑ i ∈ patches m b N I, f i := by
  let J := patches m b N I
  have he (x) (hx : x ∈ I) :
      (∑ i ∈ patch m b N x, f i) = ∑ i ∈ J, if i ∈ patch m b N x then f i else 0 := by
    rw [←sum_filter]
    have h : J.filter (fun i => i ∈ patch m b N x) = patch m b N x := by
      ext i
      exact ⟨fun hi => (mem_filter.mp hi).2,
        fun hi => mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,hx,hi⟩,hi⟩⟩
    rw [h]
  rw [sum_congr rfl he,sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (overlap (b:=b) (N:=N) I i)) (hf i)

lemma double_overlap (b : Bool) (N : ℕ) (I : Finset Cell) (f : Site m → Site m → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) :
    (∑ x ∈ I, ∑ y ∈ I, ∑ i ∈ patch m b N x, ∑ j ∈ patch m b N y, f i j) ≤
    169 * (169 * ∑ i ∈ patches m b N I, ∑ j ∈ patches m b N I, f i j) := by
  calc
    _ ≤ ∑ x ∈ I, ∑ i ∈ patch m b N x, 169 * ∑ j ∈ patches m b N I, f i j := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm (s:=I)]
      exact sum_le_sum fun i _ => overlap_sum _ _ I (f i) (hf i)
    _ ≤ _ := by
      simp_rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left
        (overlap_sum b N I (fun i => ∑ j ∈ patches m b N I, f i j)
          (fun i => sum_nonneg fun j _ => hf i j)) (by norm_num)

end Debye.Cross.Cordon
