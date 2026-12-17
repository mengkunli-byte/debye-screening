import DBPairTile

/-! # Exact rectangle identities on the refining net -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Debye.Pair

abbrev Space := Plane × Plane
variable {μ : Law} {s t : Bool} {C c : ℝ} {q r : Square} {D : ℝ}
variable {A B : Tile} {I : Gen}

lemma val_exact (h : Bound μ s t C c) (hd : UnitPair q r D)
    (ha : A.set ⊆ q.closed) (hb : B.set ⊆ r.closed) :
    cov μ s t (chi A) (chi B) =
      (volume.real A.set * volume.real B.set) • val μ s t A B := by
  rw [val,ite_eq_left (show Usable A B from ⟨q,r,D,hd,ha,hb⟩),Complex.real_smul]
  by_cases he : volume.real A.set * volume.real B.set = 0
  · have hu := cov_chi h hd ha hb
    rw [he,mul_zero] at hu
    rw [he,Complex.ofReal_zero,zero_mul]
    exact norm_le_zero_iff.1 hu
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr he)]

lemma piece_eq {p : Tag I} (ha : A ∈ I) {x : Plane} (hx : x ∈ (piece A p).set) :
    (piece A p).set = (atom p).set := by
  have hp : tag I x = p := hx.2.2
  subst p
  exact Set.inter_eq_self_of_subset_right (atom_sub ha hx.1)

lemma val_congr {A' B' : Tile} (ha : A.set = A'.set) (hb : B.set = B'.set) :
    val μ s t A B = val μ s t A' B' := by
  have he : ∀ {P Q : Tile}, P.set = Q.set → chi P = chi Q := by
    intro P Q h
    simp only [chi, h]
  unfold val Usable
  simp only [ha,hb,he ha,he hb]

lemma piece_int (h : Bound μ s t C c) (hd : UnitPair q r D)
    (ha : A.set ⊆ q.closed) (hb : B.set ⊆ r.closed) (hia : A ∈ I) (hib : B ∈ I)
    (p v : Tag I) :
    cov μ s t (chi (piece A p)) (chi (piece B v)) =
      ∫ z in (piece A p).set ×ˢ (piece B v).set, kern μ s t I z := by
  rw [val_exact h hd (Set.inter_subset_left.trans ha) (Set.inter_subset_left.trans hb)]
  have hi := ((piece A p).ok.prod (piece B v).ok)
  rw [setIntegral_congr_fun (g := fun _ => val μ s t (piece A p) (piece B v)) hi ?_,
    setIntegral_const, Measure.volume_eq_prod Plane Plane, measureReal_prod_prod]
  intro z hz
  have h₁ : tag I z.1 = p := hz.1.2.2
  have h₂ : tag I z.2 = v := hz.2.2.2
  unfold kern
  rw [h₁,h₂]
  exact val_congr (piece_eq hia hz.1).symm (piece_eq hib hz.2).symm

def test (w u : Weight) (s t : Bool) (z : Space) :=
  signed (w z.1) s * signed (u z.2) t

lemma test_chi (A B : Tile) (s t : Bool) (z : Space) (ρ : Space → ℂ) :
    test (chi A) (chi B) s t z * ρ z = (A.set ×ˢ B.set).indicator ρ z := by
  by_cases h : z.1 ∈ A.set <;> by_cases k : z.2 ∈ B.set <;>
    cases s <;> cases t <;> simp [test,chi,signed,h,k]

lemma expansion {α β : Type} [Fintype α] [Fintype β]
    (hl : Linear μ) {A : α → Tile} {B : β → Tile} {ρ : Space → ℂ}
    {w u : Weight} {a : α → ℂ} {b : β → ℂ}
    (hw : ∀ x, w x = ∑ i, a i * chi (A i) x) (hu : ∀ y, u y = ∑ j, b j * chi (B j) y)
    (hi : ∀ i j, IntegrableOn ρ ((A i).set ×ˢ (B j).set))
    (he : ∀ i j, cov μ s t (chi (A i)) (chi (B j)) =
      ∫ z in (A i).set ×ˢ (B j).set, ρ z) :
    cov μ s t w u = ∫ z, test w u s t z * ρ z := by
  let F (i : α) (j : β) := ((A i).set ×ˢ (B j).set).indicator ρ
  have hF (i : α) (j : β) : Integrable (fun z => signed (a i) s *
      (signed (b j) t * F i j z)) :=
    (((integrable_indicator_iff ((A i).ok.prod (B j).ok)).2 (hi i j)).const_mul _).const_mul _
  have hsum : (fun z => test w u s t z * ρ z) =
      (fun z => ∑ i, ∑ j, signed (a i) s * (signed (b j) t * F i j z)) := by
    funext z
    unfold test
    rw [hw,hu,Grid.signed_sum,Grid.signed_sum,sum_mul,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [F]
    rw [← test_chi _ _ s t, Grid.signed_mul, Grid.signed_mul]
    unfold test
    ring
  rw [hsum,integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hF i j)),
    hl s t a (fun i => chi (A i)) w u hw]
  refine sum_congr rfl fun i _ => ?_
  rw [swap,hl t s b (fun j => chi (B j)) _ _ hu,mul_sum,
    integral_finsetSum _ (fun j _ => hF i j)]
  refine sum_congr rfl fun j _ => ?_
  rw [swap, he, integral_const_mul,integral_const_mul]
  dsimp only [F]
  rw [integral_indicator ((A i).ok.prod (B j).ok)]

lemma envelope_cont (C c : ℝ) : Continuous (envelope C c) := by
  unfold envelope sep
  fun_prop

lemma kern_int (hc : 0 < C) (h : Bound μ s t C c) (I : Gen)
    {S : Set Space} (hs : IsCompact S) : IntegrableOn (kern μ s t I) S := by
  refine ((envelope_cont C c).continuousOn.integrableOn_compact hs).mono'
    (kern_meas μ s t I).aestronglyMeasurable (Eventually.of_forall (kern_major hc h I))

lemma eventual_eq (hc : 0 < C) (h : Bound μ s t C c) (hl : Linear μ)
    (hd : UnitPair q r D) (ha : A.set ⊆ q.closed) (hb : B.set ⊆ r.closed) :
    ∀ᶠ I : Gen in atTop, cov μ s t (chi A) (chi B) =
      ∫ z in A.set ×ˢ B.set, kern μ s t I z := by
  filter_upwards [eventually_ge_atTop ({A,B} : Gen)] with I hi
  have hia : A ∈ I := hi (by simp)
  have hib : B ∈ I := hi (by simp)
  have hh := expansion (s:=s) (t:=t) (ρ:=kern μ s t I) hl
    (A := fun p : Tag I => piece A p) (B := fun v : Tag I => piece B v)
    (a:=fun _ => 1) (b:=fun _ => 1) (chi_sum hia) (chi_sum hib)
    (fun p v => (kern_int hc h I ((compact q).prod (compact r))).mono_set
      (Set.prod_mono (Set.inter_subset_left.trans ha) (Set.inter_subset_left.trans hb)))
    (piece_int h hd ha hb hia hib)
  simpa only [test_chi, integral_indicator (A.ok.prod B.ok)] using hh

end Debye.Pair
