import DBTubeZone

/-! Uniform envelopes in central patches and cut strips. Here the
eventual width is chosen before the mesh; no wall assumptions survive. -/
open MeasureTheory Filter Finset
open scoped Classical
noncomputable section
namespace Debye.Cross.Cordon
open Grid Tube
variable {s r m N J : ℕ} {β z bK η : ℝ} {D : Strip} {x y : Cell} {b : Bool}

def onWall (B : RealBox (Site m)) (b : Bool) (N : ℕ) (E : Finset Cell)
    (t K L : ℝ) : Prop :=
  ∀ x ∈ E, ∀ d, ∃ Z : Zone m b N x d, Z.Budget B (area N t) K L

lemma strip_collar (hs : 1000 ≤ D.r) (hx : D.Inside η x)
    (hy : localTo 7 x y) : D.rim y := by
  have hs' : (1000:ℝ) ≤ D.r := by exact_mod_cast hs
  have h₁ : (x.1:ℝ) ≤ y.1+7 := by exact_mod_cast hy.1
  have h₂ : (y.1:ℝ) ≤ x.1+7 := by exact_mod_cast hy.2.1
  have h₃ : (x.2:ℝ) ≤ y.2+7 := by exact_mod_cast hy.2.2.1
  have h₄ : (y.2:ℝ) ≤ x.2+7 := by exact_mod_cast hy.2.2.2
  obtain ⟨ha,hb⟩ := abs_le.mp hx.1
  obtain ⟨hc,hd⟩ := abs_le.mp hx.2.1
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith [Int.floor_le D.center,Int.lt_floor_add_one D.center]

lemma strip_inner (_hr : 0<r) (he : Eligible (unitZone (4*r)) η r J D)
    (hx : D.Inside η x) : Roomy (4*r) x := by
  obtain ⟨_,hrd,u,hu,hD⟩ := he
  have hs' : (D.r:ℝ) ≤ r := by exact_mod_cast hrd
  obtain ⟨ha,hb⟩ := abs_le.mp hx.1
  obtain ⟨hc,hd⟩ := abs_le.mp hx.2.1
  obtain ⟨he,hf⟩ := abs_le.mp hD.1
  obtain ⟨hg,hh⟩ := abs_le.mp hD.2.1
  have hn := Nat.cast_nonneg (α:=ℝ) r
  have h₁ : u.1 ≤ x.1+r := by exact_mod_cast (show (u.1:ℝ) ≤ x.1+r by linarith)
  have h₂ : x.1 ≤ u.1+r := by exact_mod_cast (show (x.1:ℝ) ≤ u.1+r by linarith)
  have h₃ : u.2 ≤ x.2+r := by exact_mod_cast (show (u.2:ℝ) ≤ x.2+r by linarith)
  have h₄ : x.2 ≤ u.2+r := by exact_mod_cast (show (x.2:ℝ) ≤ u.2+r by linarith)
  simp only [unitZone,mem_product,mem_Ico] at hu
  unfold Roomy
  omega

lemma step_adj {i j : Site m} (hN : 0<N) (h : Grid.step i j) :
    Adj (project b N i) (project b N j) := by
  have he := (grid_edge h).coarse_step hN (0,0)
  have ha : Adj (cellAt (0,0) N (lattice i)) (cellAt (0,0) N (lattice j)) := by
    rcases he with he|he
    · rw [he]; exact around _
    exact he.adj
  obtain ⟨ha,hb,hc,hd⟩ := ha
  cases b
  · exact ⟨ha,hb,hc,hd⟩
  exact ⟨hc,hd,ha,hb⟩

lemma heat_small (hs : 1000 ≤ s) : heat s ≤ 1 := by
  have hs' : (1000:ℝ) ≤ s := by exact_mod_cast hs
  have hv : 1 ≤ 48*(s:ℝ) := by linarith
  have hu := Real.pow_div_factorial_le_exp _ (Real.log_nonneg hv) 6
  rw [Real.exp_log (by linarith)] at hu
  norm_num [Nat.factorial] at hu
  rw [heat,div_le_one (by have : 0<(s:ℝ) := (by linarith); positivity)]
  nlinarith [show 720 ≤ 48*(s:ℝ) by linarith]

theorem wall_lower {β z bK : ℝ} (hd : 0<β) (hd1 : β<1) :
    ∃ t K L : ℝ,0<t ∧ 0<K ∧ 0<L ∧ ∀ η : ℝ,0<η → ∀ J : ℕ,
      ∀ᶠ r in (atTop : Filter ℕ), ∀ᶠ N in (atTop : Filter ℕ), ∀ b : Bool,
        onWall (massive β z bK (4*r) N) b N (unitZone (4*r)) t K L ∧
        ∀ D, Eligible (unitZone (4*r)) η r J D →
          onWall (cutBox (massive β z bK (4*r) N) b N D) b N
            (stripCells (Cross.side (4*r*N)) b N η D) t K L := by
  obtain ⟨q,hq,hq'⟩ := exists_between hd1
  refine ⟨scale β,loss β,(pay β bK q z)^2, scale_pos hd, loss_pos hd,
    sq_pos_of_pos (pay_pos _ _ _ _),?_⟩
  intro η _ J
  filter_upwards [eventually_ge_atTop (1000 * 2^J : ℕ),eventually_ge_atTop (1000:ℕ)]
    with r hr hr'
  filter_upwards [eventually_ge_atTop (8:ℕ)] with N hn
  intro b
  have hN : 0 < N := by omega
  have hs : 0 < 4*r := by omega
  have ht : 0 < heat (4*r)*(mesh N)^2 := by
    have := heat_pos hs
    unfold mesh
    positivity
  have hu : heat (4*r)*(mesh N)^2 ≤ (mesh N)^2 :=
    mul_le_of_le_one_left (sq_nonneg _) (heat_small (by omega))
  constructor
  · intro x hx a
    have hm : Roomy (4*r) x := by
      simp only [unitZone,mem_product,mem_Ico] at hx
      unfold Roomy
      omega
    exact Tube.make hm a (warm hd hs hN) ⟨fun _=>add_zero _,rfl,Subset.refl _,fun _ he _=>he⟩
      (fun _=>rfl) hd hq hq' ht hu hn
  intro D hD x hx a
  have hx' := (mem_filter.mp hx).2
  have hd' : 1000 ≤ D.r := le_trans ((Nat.le_div_iff_mul_le (by positivity)).mpr hr) hD.1
  refine Tube.make (strip_inner (by omega) hD hx') a (cut_warm hd hs hN)
    ⟨fun _=>add_zero _,rfl,filter_subset _ _,?_⟩ (fun _=>rfl) hd hq hq' ht hu hn
  intro e he hp
  have ha := step_adj (b:=b) hN ((Grid.mem_bonds _).mp he)
  have hb : localTo 6 x (project b N e.1) ∨ localTo 6 x (project b N e.2) :=
    by
      simp only [patch,mem_filter,mem_univ,true_and] at hp
      exact hp
  unfold localTo at hb
  unfold Adj at ha
  simp only [cutBox,mem_filter]
  refine ⟨he,strip_collar hd' hx' ?_,strip_collar hd' hx' ?_⟩ <;> unfold localTo <;> omega
#print axioms wall_lower
end Debye.Cross.Cordon
