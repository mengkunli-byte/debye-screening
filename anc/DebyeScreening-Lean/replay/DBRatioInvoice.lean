import DBRatioBoost

/-! The exact refinement theorem. Its hypotheses concern only two
individual patches; all the joint identities, sign comparisons and
normalization steps are internal. -/

open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

variable {ι : Type} [DecidableEq ι] [Fintype ι] {I J K S T H X Y : Finset ι} {B : RealBox ι}

variable {R : RealBox ι} {u v : ι → ℝ} {D E σ : ℝ}
  {Z : ℕ → ℕ → ℝ} {i j : ℕ}

def current (R : RealBox ι) (hr : R.Grounded) (σ : ℝ) (hs : 0 ≤ σ) :
    History ι := ⟨R,hr,fun _ => σ,fun _ => hs⟩

lemma boost_single (h : Admits B Hᶜ) (hr : R.Grounded)
    (hu : CoordLip u (charge B H I X D)) :
    (∫ x,charge B H I X D x ∂(boost B H R).law) =
    ∫ x,charge B H I X D x ∂(ground B H).law := by
  have h₁ := ground_grounded _ _ h
  have h₂ := boost_ok _ _ _ h hr
  have := (ground B H).prob h₁
  have := (boost B H R).prob h₂
  exact boost_free h hr (charge_wipe _ _ _ _ _)
    ((hu.mem ((ground B H).coord_L2 h₁)).integrable (by norm_num))
    ((hu.mem ((boost B H R).coord_L2 h₂)).integrable (by norm_num))

lemma boost_pair (h : Admits B Hᶜ) (hr : R.Grounded)
    (hu : CoordLip u (charge B H I X D)) (hv : CoordLip v (charge B H J Y E)) :
    (∫ x,charge B H I X D x * charge B H J Y E x ∂(boost B H R).law) =
    ∫ x,charge B H I X D x * charge B H J Y E x ∂(ground B H).law := by
  have h₁ := ground_grounded _ _ h
  have h₂ := boost_ok _ _ _ h hr
  have := (ground B H).prob h₁
  have := (boost B H R).prob h₂
  exact boost_free h hr (fun _ => by rw [charge_wipe,charge_wipe])
    ((hu.mem ((ground B H).coord_L2 h₁)).integrable_mul (hv.mem ((ground B H).coord_L2 h₁)))
    ((hu.mem ((boost B H R).coord_L2 h₂)).integrable_mul (hv.mem ((boost B H R).coord_L2 h₂)))

theorem Vessel.prepared (P : Vessel ι) (hh : H.Nonempty)
    (hx : X ⊆ I) (hy : Y ⊆ J) (h : Split P.B I J) (hr : R.Grounded)
    (hd : 0 < D) (he : 0 < E)
    (hu : CoordLip u (charge P.B H I X D)) (hv : CoordLip v (charge P.B H J Y E)) :
    Effective P H X Y (boost P.B H R) D E (charge P.B H I X D) (charge P.B H J Y E) := by
  have hi := P.interior H hh
  have hw := P.effective hh hx hy h hd he
  constructor
  · rw [hw.left,onePin_eq,onePin_eq,boost_single hi hr hu]
  · rw [hw.right,onePin_eq,onePin_eq,boost_single hi hr hv]
  rw [hw.both,mixedPin_eq,mixedPin_eq,boost_pair hi hr hu hv]

theorem Vessel.insert_ledger (P : Vessel ι) (hh : H.Nonempty)
    (hx : X ⊆ I) (hy : Y ⊆ J) (h : Split P.B I J)
    (hr : R.Grounded) (hs : 0 ≤ σ)
    (h₀ : Z i j = P.amount H) (h₁ : Z (i+1) j = P.amount (H ∪ X))
    (h₂ : Z i (j+1) = P.amount (H ∪ Y)) (h₃ : Z (i+1) (j+1) = P.amount (H ∪ X ∪ Y))
    (hd : 0 < D) (he : 0 < E)
    (hd' : D ≤ P.amount (H ∪ X) / P.amount H)
    (he' : E ≤ P.amount (H ∪ Y) / P.amount H)
    (hu : CoordLip (fun x => σ*u x) (charge P.B H I X D))
    (hv : CoordLip (fun x => σ*v x) (charge P.B H J Y E))
    (hl : ∀ x ∉ H,∀ y ∉ H, fieldCov (ground P.B H).law x y ≤ fieldCov R.law x y) :
    Insertion Z i j u v (current R hr σ hs).kernel := by
  have hp := (P.amount_pos H).ne'
  have hw := P.prepared hh hx hy h hr hd he hu hv
  apply hw.insertion h₀ h₁ h₂ h₃ (boost_ok _ _ _ (P.interior H hh) hr) hd he _ _ hu hv
  · intro x y
    rw [sq]
    exact mul_le_mul_of_nonneg_left (boost_control (P.interior H hh) P.pos hr hl x y)
      (mul_nonneg hs hs)
  · rw [hw.left,mul_div_cancel_left₀ _ hp,onePin_eq] at hd'
    exact le_of_mul_le_mul_left (by rw [mul_one];exact hd') hd
  rw [hw.right,mul_div_cancel_left₀ _ hp,onePin_eq] at he'
  exact le_of_mul_le_mul_left (by rw [mul_one];exact he') he

end Debye.Pins
