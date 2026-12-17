import DBTileGrid

/-! Union over the starting cells of a bounded patch. Neither the
number of fine lattice sites nor the number of cells in the full box
appears in the prefactor. -/
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace Debye.Cross
open RealBox
variable {d n L R H : ℕ} {o x : Cell} {T C D p : ℝ}
    {J : Cell → Finset (Grid.Site d)} {a b : Grid.Site d → ℝ}

def starts (o : Cell) (R : ℕ) (a : Grid.Site d → ℝ) :=
  (univ.filter fun i => a i ≠ 0).image fun i => cellAt o R (lattice i)

def subpatch (o : Cell) (R : ℕ) (a : Grid.Site d → ℝ) (x : Cell) :=
  fun i => if cellAt o R (lattice i) = x then a i else 0

lemma subpatch_at {i : Grid.Site d} (hi : subpatch o R a x i ≠ 0) :
    cellAt o R (lattice i) = x ∧ a i ≠ 0 := by
  by_cases h : cellAt o R (lattice i) = x <;> simp_all [subpatch]

lemma start_chain {S : Finset (Grid.Site d × Grid.Site d)} (h : connected a b S) :
    ∃ x ∈ starts o R a, connected (subpatch o R a x) b S := by
  obtain ⟨w,l,ha,hw,hb⟩ := (connected_iff_chain a b S).mp h
  exact ⟨_,mem_image.mpr ⟨w 0,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩,
    (connected_iff_chain _ _ _).mpr ⟨w,l,by simp [subpatch,ha],hw,hb⟩⟩

lemma axis_span (hR : 0 < R) {i j u : ℕ} (hi : u ≤ i) (hj : u ≤ j)
    (hh : |(i:ℝ)-j| ≤ (H:ℝ)*R) : axis u R i ≤ axis u R j + H := by
  have h : i ≤ j + H*R := by
    exact_mod_cast (show (i:ℝ) ≤ j+H*(R:ℝ) from by linarith [le_abs_self ((i:ℝ)-j)])
  have h₁ := (axis_loc hR hi).1
  have h₂ := (axis_loc hR hj).2
  refine Nat.le_of_lt_succ ((Nat.mul_lt_mul_right hR).mp ?_)
  rw [Nat.succ_mul,add_mul]
  omega

structure Surround (o : Cell) (R n : ℕ) (H : ℕ) (D : ℝ) (a b : Grid.Site d → ℝ) :
    Prop where
  size : 0 < R
  large : 3 ≤ D
  start : ∀ i j, a i ≠ 0 → a j ≠ 0 → dist (lattice i) (lattice j) ≤ (H:ℝ)*R
  ends : ∀ i j, a i ≠ 0 → b j ≠ 0 → (D+1)*R ≤ dist (lattice i) (lattice j)
  domain : ∀ i j : Grid.Site d, a i ≠ 0 → dist (lattice i) (lattice j) ≤ (D+1)*R+1 →
    interior o R n (lattice j)

lemma Surround.protected (h : Surround o R n H D a b) (x : Cell) :
    Protected o R n x D (subpatch o R a x) b :=
  ⟨h.size,h.large,fun _ hi => (subpatch_at hi).1,
   fun _ _ hi => h.ends _ _ (subpatch_at hi).2,
   fun _ _ hi => h.domain _ _ (subpatch_at hi).2⟩

lemma Surround.inside (h : Surround o R n H D a b) {i} (hi : a i ≠ 0) :
    interior o R n (lattice i) := by
  apply h.domain i _ hi
  rw [dist,sub_self,sub_self,abs_zero,max_self]
  have : 0 < D := by linarith [h.large]
  positivity

lemma Surround.count (h : Surround o R n H D a b) :
    (starts o R a).card ≤ (2*H+1)^2 := by
  rcases (starts o R a).eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have ha := (mem_filter.mp hi).2
  let I := fun k => Icc (k-H) (k+H)
  have hI (k : ℕ) : (I k).card ≤ 2*H+1 := by unfold I; rw [Nat.card_Icc]; omega
  have hi' := h.inside ha
  let t := cellAt o R (lattice i)
  have hb : starts o R a ⊆ I t.1 ×ˢ I t.2 := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have hj' := h.inside (mem_filter.mp hj).2
    have hxy := max_le_iff.mp (h.start i j ha (mem_filter.mp hj).2)
    have hyx := max_le_iff.mp (h.start j i (mem_filter.mp hj).2 ha)
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr
      (axis_span h.size hi'.1 hj'.1 hxy.1),axis_span h.size hj'.1 hi'.1 hyx.1⟩,
      mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr
      (axis_span h.size hi'.2.1 hj'.2.1 hxy.2),axis_span h.size hj'.2.1 hi'.2.1 hyx.2⟩⟩
  refine (card_le_card hb).trans ?_
  rw [card_product,sq]
  exact Nat.mul_le_mul (hI _) (hI _)

theorem patch_bound (B : RealBox (Grid.Site d)) (h : B.Grounded)
    (hb : B.bonds ⊆ Grid.bonds d) (hχ : FieldChi B C) (ht : Tile n L J)
    (hC : C/L ≤ 1/4) (hT : 1 ≤ 2*T) (hn : 0 < n)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : Rate p) (ha : Control B o R n J L T p)
    (hg : Surround o R n H D a b) :
    B.probConnect a b ≤ ((2*H+1:ℕ):ℝ)^2 *
      (Real.exp (-D)+Real.exp (-(n:ℝ)/8)+16*(C/L)/mass n) := by
  have := B.marked_prob h
  let E := fun x => B.reach (subpatch o R a x) b
  have hu : B.reach a b ⊆ ⋃ x ∈ starts o R a, E x := by
    intro ω hω
    obtain ⟨x,hx,hc⟩ := start_chain (o:=o) (R:=R) hω.2
    exact Set.mem_iUnion₂.mpr ⟨x,hx,hω.1,hc⟩
  let Z := Real.exp (-D)+Real.exp (-(n:ℝ)/8)+16*(C/L)/mass n
  have hz (x : Cell) : B.marked.real (E x) ≤ Z := by
    unfold E
    rw [B.marked_connection _ _ h]
    exact physical_bound B h hb hχ ht hC hT hn hp hp' hr ha (hg.protected x)
  rw [← B.marked_connection _ _ h]
  apply (measureReal_mono hu (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (sum_le_sum (g:=fun _ => Z) (fun x _ => hz x)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg.count)
    (measureReal_nonneg.trans (hz (0,0)))

end Debye.Cross
