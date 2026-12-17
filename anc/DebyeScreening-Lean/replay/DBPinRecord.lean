import DBPinBatch

/-! A real grounded history with a dummy, zero-scale record before
the first observation.  The scale is precisely the square of the mesh. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Pins
open RealBox Grid
variable {m n k l R : ℕ} {d z bK C A : ℝ}
    (P : Vessel (Site m)) (p : Site m)

def blank (p : Site m) : History (Site m) :=
  ⟨ground P.B univ,ground_grounded _ _ (P.interior _ ⟨p,mem_univ _⟩),0,fun _ => le_rfl⟩

def record (p : Site m) (n : ℕ) (H : Finset (Site m)) : History (Site m) :=
  if h : H.Nonempty then
    current (ground P.B H) (ground_grounded _ _ (P.interior _ h))
      ((n:ℝ)⁻¹ ^ 2) (sq_nonneg _)
  else blank P p

lemma record_eq (p : Site m) (n : ℕ) (H : Finset (Site m)) (h : H.Nonempty) :
    record P p n H = current (ground P.B H) (ground_grounded _ _ (P.interior _ h))
      ((n:ℝ)⁻¹ ^ 2) (sq_nonneg _) := dite_eq_left h

lemma record_zero (p : Site m) (n : ℕ) :
    (record P p n ∅).meanSquare = 0 := by
  simp [record,History.meanSquare,blank,fieldSum]

lemma dummy_le (H : Finset (Site m)) (hn : 0 < n) (hR : m ≤ 49*R*n) :
    H.card * (((n:ℝ)⁻¹ ^ 2)^2/2) ≤ 49^2 * (R:ℝ)^2 := by
  have he : (H.card:ℝ) ≤ (49*(R:ℝ)*n)^2 := by
    exact_mod_cast ((show H.card ≤ m^2 by simpa [sq] using card_le_univ H).trans
      (Nat.pow_le_pow_left hR 2))
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (((n:ℝ)⁻¹ ^ 2)^2/2))).trans ?_
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ h (n:=2))
    (sq_nonneg (R:ℝ)),sq_nonneg (R:ℝ)]

lemma record_cap {H : Finset (Site m)} (hH : H.Nonempty) (hn : 0 < n)
    (hR : m ≤ 49*R*n) :
    (record P p n H).meanSquare ≤ 49^4*(R:ℝ)^4 *
      (∫ x,(fullMean (wipe H x))^2 ∂(ground P.B H).law) + 49^2*(R:ℝ)^2 := by
  rw [record_eq _ _ _ _ hH]
  have he := current_cost (P.interior _ hH) P.pos (sq_nonneg ((n:ℝ)⁻¹))
  rw [←probe_ground (P.interior _ hH)] at he
  refine he.trans (add_le_add ?_ (dummy_le _ hn hR))
  have hm := p.1.pos
  have ht : (m:ℝ) ≤ 49*R*n := by exact_mod_cast hR
  have he' (x : Heights m) : fieldSum (wipe H (fun _ => (n:ℝ)⁻¹ ^ 2)) x ^ 2 =
      ((m:ℝ)/n)^4 * (fullMean (wipe H x))^2 := by
    rw [←wipe_sum]
    simp only [fieldSum,fullMean,←mul_sum]
    field_simp
  simp_rw [he']
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun x => sq_nonneg _)
  rw [←mul_pow]
  exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr ht) _

theorem record_le (hd : 0 < d) (ha : 0 ≤ rowAct d z bK n)
    (hc : 0 ≤ C) (h : SLoss d z bK C) (hn : 16 ≤ n)
    (hR : m ≤ 49*R*n) (hB : P.B = box m d (rowAct d z bK n) 0 .N)
    (G : Pool m n k) (hl : 0 < l) (hk : l≤k)
    (w : Equiv.Perm (Fin k)) (H : Finset (Site m))
    (hw : ∀ j : Fin l, G.seen (w (Fin.castLE hk j)) ⊆ H) :
    (record P p n H).meanSquare ≤ G.bill p d z bK C R hk w := by
  have hH : H.Nonempty := (G.seen_ne _).mono (hw ⟨0,hl⟩)
  have he := record_cap P p hH (by omega : 0 < n) hR
  rw [hB] at he
  exact he.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (G.forecast_valid p hd ha hc h hn (Pool.take hk w) hl H hw) (by positivity)) _)

end Debye.Pins
