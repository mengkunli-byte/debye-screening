import DBPlasmaExp

/-! Untilting identities for the neutral plasma: off-charge terms vanish,
and labelled neutral moments use the ordered density. The input is an
identity of bare moments, not a fact about activity or marked inserts. -/

open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.Plasma

structure Bare (d : ℝ) (q : Square) (μ : Law) : Prop where
  int : ∀ k, IntegrableOn (density d k) (config q k)
  neutral : ∀ k (W : Marks k → Weight),
    (∫ a, ∏ i, signed (a.2 (W i)) i.2 ∂μ) =
    ∫ x in config q k, (∏ i, signed (W i (x i)) i.2) * (density d k x : ℂ)
  off : ∀ n m, n ≠ m → ∀ (w : Fin n → Weight) (v : Fin m → Weight),
    (∫ a, (∏ i, a.2 (w i)) * (∏ j, star (a.2 (v j))) ∂μ) = 0

variable {d : ℝ} {q : Square} {μ : Law}

def plus (s : Bool) : ℕ := if s = true then 1 else 0
def minus (s : Bool) : ℕ := if s = false then 1 else 0

def Carries (q : Square) (p m : ℕ) (F : Sample → ℂ) : Prop :=
  ∀ i j : ℕ, ∃ (w : Fin (i+p) → Weight) (v : Fin (j+m) → Weight),
    ∀ a : Sample, mon q i j a * F a =
      (∏ l, a.2 (w l)) * (∏ l, star (a.2 (v l)))

lemma carries_empty (q : Square) : Carries q 0 0 (fun _ => 1) := by
  intro i j
  exact ⟨fun _ => q.window, fun _ => q.window, fun a => by simp [mon]⟩

lemma Carries.add {p m : ℕ} {F : Sample → ℂ} (h : Carries q p m F) (s : Bool) (w : Weight) :
    Carries q (p+plus s) (m+minus s) (fun a => F a * Vertex w s a) := by
  intro i j
  obtain ⟨f,g,hfg⟩ := h i j
  cases s
  · refine ⟨f, Fin.cons w g, fun a => ?_⟩
    change mon q i j a * (F a * Vertex w false a) =
      (∏ l, a.2 (f l)) * ∏ l : Fin (j+m+1), star (a.2 (Fin.cons (α:=fun _ => Weight) w g l))
    rw [← mul_assoc, hfg, Fin.prod_univ_succ (n:=j+m)]
    simp [Vertex, signed]
    ring
  · refine ⟨Fin.cons w f, g, fun a => ?_⟩
    change mon q i j a * (F a * Vertex w true a) =
      (∏ l : Fin (i+p+1), a.2 (Fin.cons (α:=fun _ => Weight) w f l)) * ∏ l, star (a.2 (g l))
    rw [← mul_assoc, hfg, Fin.prod_univ_succ (n:=i+p)]
    simp [Vertex, signed]
    ring

lemma carries_one (q : Square) (s : Bool) (w : Weight) :
    Carries q (plus s) (minus s) (Vertex w s) := by
  simpa using (carries_empty q).add s w

lemma Carries.off {p m : ℕ} {F : Sample → ℂ} (h : Carries q p m F)
    (hB : Bare d q μ) (i j : ℕ) (hn : i+p ≠ j+m) :
    (∫ a, mon q i j a * F a ∂μ) = 0 := by
  obtain ⟨w,v,hwv⟩ := h i j
  simp_rw [hwv]
  exact hB.off _ _ hn w v

variable {k : ℕ}

lemma measurable_config (q : Square) (k : ℕ) : MeasurableSet (config q k) := by
  have hi : MeasurableSet q.inside := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  rw [show config q k = ⋂ i : Marks k, {x : Positions k | x i ∈ q.inside} by ext; simp [config]]
  exact MeasurableSet.iInter fun i => hi.preimage (measurable_pi_apply i)

def countSign (s : Bool) (S : Finset (Marks k)) : ℕ :=
  (S.filter fun i => i.2 = s).card

lemma count_univ (s : Bool) : countSign (k:=k) s univ = k := by
  rw [countSign, show ({i : Marks k | i.2 = s} : Finset _) = univ ×ˢ ({s} : Finset Bool) by ext ⟨a,t⟩; simp [eq_comm]]
  simp

lemma count_erase (s : Bool) (S : Finset (Marks k)) (i : Marks k) (hi : i ∈ S) :
    countSign s (S.erase i) = countSign s S - if i.2 = s then 1 else 0 := by
  unfold countSign
  rw [Finset.filter_erase]
  by_cases h : i.2 = s
  · rw [ite_eq_left h, card_erase_of_mem (mem_filter.mpr ⟨hi,h⟩)]
  · simp [h]

lemma prod_signed (S : Finset (Marks k)) (z : ℂ) :
    (∏ l ∈ S, signed z l.2) = z^(countSign true S) * (star z)^(countSign false S) := by
  simp only [signed, countSign, prod_ite, prod_const, Bool.not_eq_true]

lemma signed_one (s : Bool) : signed 1 s = 1 := by cases s <;> simp [signed]

lemma Bare.empty (h : Bare d q μ) (k : ℕ) :
    (∫ a, mon q k k a ∂μ) = ((∫ x in config q k, density d k x : ℝ) : ℂ) := by
  have H := h.neutral k (fun _ => q.window)
  simp only [prod_signed, count_univ] at H
  unfold mon
  rw [H, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurable_config q k)] with x hx
  have hh : ∀ i, signed (q.window (x i)) i.2 = 1 := fun i => by
    simp [Square.window, hx i, signed_one]
  simp [hh]

end Debye.Plasma
