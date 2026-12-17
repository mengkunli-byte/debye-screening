import DBRatioDyadic
import DBRatioShell
import DBRatioMarks
import DBRatioWindows

/-! From one-patch normalised score bounds to the two-patch controls,
including the radius weights, fourth moments and both exhaustion filters. -/
open MeasureTheory Filter Finset
open scoped Classical
noncomputable section
namespace Debye.Grid

variable {Q q r : Square} {j : ℕ} {d z bK c C D L K M N : ℝ}

/-- The local input is only a Lipschitz bound on one conditional mean.
It makes no reference to the connection event or to any other patch. -/
def ShellScore (Q q : Square) (j : ℕ) (d z bK L M : ℝ)
    (f : Heights (order Q j) → ℝ) : Prop :=
  ∀ s : Fin j, CoordLip (collarRate Q q (L*M) s)
    ((stage d z bK Q j).patch (inner Q q s) f)

def Slot (d z bK L M : ℝ) (q : Square) (F : Sample → ℝ) : Prop :=
  ∀ᶠ Q in Square.exhaust, ∀ᶠ j in atTop,
    MemLp (F ∘ view d bK Q j) 2 (stage d z bK Q j).law ∧
    Local Q q j (F ∘ view d bK Q j) ∧
    ShellScore Q q j d z bK L M (F ∘ view d bK Q j)

lemma shield_load (hj : 4 ≤ j) {P : SquareBlock (order Q j) (tube q j)}
    (hP : Encloses Q q j P) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hK : L*(2*q.radius+9)^2 ≤ K) (i : Site (order Q j)) :
    (∑ s : Fin j,mesh j * collarRate Q q (L*M) s i) ≤ K*M*P.vec i := by
  apply (averaged_load Q q hj hP (mul_nonneg hL hM) i).trans
  exact mul_le_mul_of_nonneg_right (le_trans (by ring_nf; exact le_rfl)
    (mul_le_mul_of_nonneg_right hK hM)) (P.vec_nonneg i)

theorem make_shield (hj : 4 ≤ j) (hs : Separated q r D) (hD : 10 ≤ D)
    {P : SquareBlock (order Q j) (tube q j)} (hP : Encloses Q q j P)
    {U : SquareBlock (order Q j) (tube r j)} (hU : Encloses Q r j U)
    {f g : Heights (order Q j) → ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hL : 0 ≤ L)
    (hK : L*(2*q.radius+9)^2 ≤ K) (hK' : L*(2*r.radius+9)^2 ≤ K)
    (hg : Local Q r j g)
    (hA : ShellScore Q q j d z bK L M f) (hT : ShellScore Q r j d z bK L N g) :
    Nonempty ((stage d z bK Q j).Shields f g P.vec U.vec (K*M) (K*N)) := by
  have hm : ∑ _ : Fin j, mesh j = 1 := by
    have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    simp [mesh,hj']
  refine ⟨⟨j,j,inner Q q,inner Q r,fun _ => mesh j,fun _ => mesh j,
    (fun _ => by unfold mesh; positivity),hm,(fun _ => by unfold mesh; positivity),hm,
    collarRate Q q (L*M),collarRate Q r (L*N),?_,?_,hA,hT,
    shield_load hj hP hM hL hK,shield_load hj hU hN hL hK'⟩⟩
  · intro s u z
    apply hg
    intro i hi
    have hn : ¬ inner Q q s i :=
      fun ht => apart hs hD (inner_bound Q q ht) (hi.trans (by linarith))
    simp only [RealBox.join_at,hn,↓reduceDIte]
  intro s t i hi
  have hn : ¬ rim Q q s i :=
    fun ht => apart hs hD ((level_margin Q q s.pos i).1.trans (ht.2.trans (rim_bound q s))) (inner_bound Q r hi)
  simp [collarRate,hn]

theorem bind_slots (hχ : GridChi d z bK C) (hpath : ConnectionDecay d z bK c)
    (hd : 0 < d) (hz : 0 ≤ z) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (R : ℝ) (hR : 0 < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q r : Square) (D : ℝ), q.radius = R → r.radius = R →
      Separated q r D → 10 ≤ D → ∀ (F G : Sample → ℝ) (M N : ℝ),
      0 ≤ M → 0 ≤ N → Slot d z bK L M q F → Slot d z bK L N r G →
      Controls d z bK K c D M N F G := by
  obtain ⟨A,hA,hp⟩ := hpath R hR
  let K := 1 + A + 16 * dyadicCost d C + L*(2*R+9)^2
  have hp' := dyadic_pos d hC
  have hK : 1 ≤ K := by unfold K; linarith [show 0 ≤ L*(2*R+9)^2 by positivity]
  have hK1 : 16*dyadicCost d C ≤ K^2 := by
    have hu : 16*dyadicCost d C ≤ K := by
      unfold K; linarith [show 0 ≤ L*(2*R+9)^2 by positivity]
    exact hu.trans (by nlinarith only [hK])
  have hK2 : A ≤ K := by unfold K; linarith [show 0 ≤ L*(2*R+9)^2 by positivity]
  have hK3 : L*(2*R+9)^2 ≤ K := by unfold K; linarith
  refine ⟨K,zero_lt_one.trans_le hK,?_⟩
  intro q r D hq hr hs hD F G M N hM hN hF hG δ hδ
  filter_upwards [hp q r D hq hr hs hD δ hδ,hχ.fourth hd hz hC,
    Square.large (‖q.center‖ + q.radius + 10),Square.large (‖r.center‖ + r.radius + 10),
    hF,hG] with Q h1 h2 h3 h4 h5 h6
  filter_upwards [h1,h2,h5,h6,eventually_ge_atTop 4] with j hj hu hf hg ht
  obtain ⟨P,hP⟩ := square_envelope Q q ht h3
  obtain ⟨U,hU⟩ := square_envelope Q r ht h4
  refine ⟨hf.1,hg.1,P.vec,U.vec,
    make_shield ht hs hD hP hU hM hN hL (by rwa [hq]) (by rwa [hr]) hg.2.1 hf.2.2 hg.2.2,
    (hu _ (tube_size q ht).1 P).trans hK1,(hu _ (tube_size r ht).1 U).trans hK1,
    (hj _ _ hP.1 hU.1).trans ?_⟩
  exact add_le_add_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA.le hK2 2)
    (Real.exp_pos _).le) _

end Debye.Grid
