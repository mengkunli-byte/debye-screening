import DBPairLinear
/-! # A directed family of simple two-mark densities

The net is indexed by *all* finite sets of bounded Borel subsets, not just
boxes with rational corners. Once a window has entered the generating family,
its exact separation bound holds there, including on its boundary. -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Debye.Pair

structure Tile where
  set : Set Plane
  ok : MeasurableSet set
  cap : Set Plane
  cpt : IsCompact cap
  sub : set ⊆ cap

def win (q : Square) : Tile :=
  have h : IsCompact q.closed := by
    simpa [Square.closed, Metric.closedBall, dist_eq_norm] using isCompact_closedBall q.center q.radius
  ⟨q.closed,h.measurableSet,q.closed,h,Set.Subset.rfl⟩

lemma compact (q : Square) : IsCompact q.closed := (win q).cpt

def chi (A : Tile) : Weight where
  toFun := A.set.indicator (fun _ => (1 : ℂ))
  bdd := ⟨1, fun x => by by_cases h : x ∈ A.set <;> simp [h]⟩
  meas := measurable_const.indicator A.ok
  compact := by
    apply HasCompactSupport.of_support_subset_isCompact A.cpt
    intro x hx
    exact A.sub (by by_contra he; exact hx (Set.indicator_of_notMem he _))

lemma chi_loc {A : Tile} {q : Square} (h : A.set ⊆ q.closed) :
    Weight.localTo (chi A) q :=
  fun _ hx => Set.indicator_of_notMem (fun hu => hx (h hu)) (fun _ => (1:ℂ))

lemma chi_int (A : Tile) : (∫ x, ‖chi A x‖) = volume.real A.set := by
  simp only [chi, norm_indicator_eq_indicator_norm, norm_one, integral_indicator A.ok,
    setIntegral_const, smul_eq_mul, mul_one]

abbrev Gen := Finset Tile
abbrev Tag (I : Gen) := I → Bool

def tag (I : Gen) (x : Plane) : Tag I := fun A => if x ∈ A.val.set then true else false

lemma tag_meas (I : Gen) : Measurable (tag I) :=
  Measurable.of_eval fun A => Measurable.ite A.val.ok measurable_const measurable_const

def atom {I : Gen} (p : Tag I) : Tile where
  set := (⋃ A : I, A.val.set) ∩ (tag I ⁻¹' {p})
  ok := (MeasurableSet.iUnion fun A => A.val.ok).inter (tag_meas I (measurableSet_singleton _))
  cap := ⋃ A : I, A.val.cap
  cpt := isCompact_iUnion fun A => A.val.cpt
  sub := fun _ hx => Set.iUnion_mono (fun A : I => A.val.sub) hx.1

lemma mem_atom {I : Gen} {A : Tile} (ha : A ∈ I) {x : Plane} (hx : x ∈ A.set) :
    x ∈ (atom (tag I x)).set := ⟨Set.mem_iUnion.2 ⟨⟨A,ha⟩, hx⟩,rfl⟩

lemma atom_sub {I : Gen} {A : Tile} (ha : A ∈ I) {x : Plane} (hx : x ∈ A.set) :
    (atom (tag I x)).set ⊆ A.set := by
  intro y hy
  have e : tag I y = tag I x := hy.2
  simpa [tag, hx] using congrFun e ⟨A,ha⟩

def piece (A : Tile) {I : Gen} (p : Tag I) : Tile :=
  ⟨A.set ∩ (atom p).set, A.ok.inter (atom p).ok, A.cap,A.cpt,fun _ hx => A.sub hx.1⟩

lemma chi_sum {I : Gen} {A : Tile} (ha : A ∈ I) (x : Plane) :
    chi A x = ∑ p : Tag I, (1:ℂ) * chi (piece A p) x := by
  rw [sum_eq_single (tag I x)]
  · by_cases hx : x ∈ A.set
    · simp [chi, piece, hx, mem_atom ha hx]
    · simp [chi,piece,hx]
  · intro p _ h
    have hn : x ∉ (piece A p).set := fun hx => h (show tag I x = p from hx.2.2).symm
    simp [chi,hn]
  · simp

def Usable (A B : Tile) : Prop :=
  ∃ q r D, UnitPair q r D ∧ A.set ⊆ q.closed ∧ B.set ⊆ r.closed

def val (μ : Law) (s t : Bool) (A B : Tile) : ℂ :=
  if Usable A B then cov μ s t (chi A) (chi B) / ((volume.real A.set * volume.real B.set : ℝ) : ℂ)
  else 0

def kern (μ : Law) (s t : Bool) (I : Gen) (z : Plane × Plane) : ℂ :=
  val μ s t (atom (tag I z.1)) (atom (tag I z.2))

lemma kern_meas (μ : Law) (s t : Bool) (I : Gen) : Measurable (kern μ s t I) :=
  (measurable_of_finite (fun p : Tag I × Tag I => val μ s t (atom p.1) (atom p.2))).comp
    (((tag_meas I).comp measurable_fst).prodMk ((tag_meas I).comp measurable_snd))

def Bound (μ : Law) (s t : Bool) (C c : ℝ) : Prop :=
  ∀ q r D, UnitPair q r D → ∀ w u : Weight, Weight.localTo w q → Weight.localTo u r →
    ‖cov μ s t w u‖ ≤ C * Real.exp (-c*D) * (∫ x, ‖w x‖) * (∫ x, ‖u x‖)

variable {μ : Law} {s t : Bool} {C c : ℝ} {q r : Square} {D : ℝ}
variable {A B : Tile}

lemma cov_chi (h : Bound μ s t C c) (hd : UnitPair q r D) (ha : A.set ⊆ q.closed)
    (hb : B.set ⊆ r.closed) :
    ‖cov μ s t (chi A) (chi B)‖ ≤ C * Real.exp (-c*D) * (volume.real A.set * volume.real B.set) := by
  simpa only [chi_int, mul_assoc] using h q r D hd _ _ (chi_loc ha) (chi_loc hb)

lemma val_bound (hc : 0 < C) (h : Bound μ s t C c) (hd : UnitPair q r D)
    (ha : A.set ⊆ q.closed) (hb : B.set ⊆ r.closed) :
    ‖val μ s t A B‖ ≤ C * Real.exp (-c*D) := by
  have hu : Usable A B := ⟨q,r,D,hd,ha,hb⟩
  have hv : 0 ≤ volume.real A.set * volume.real B.set :=
    mul_nonneg measureReal_nonneg measureReal_nonneg
  rw [val, ite_eq_left hu,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hv]
  rcases hv.eq_or_lt with hz|hp
  · rw [← hz, div_zero]; positivity
  exact (div_le_iff₀ hp).2 (cov_chi h hd ha hb)

lemma kern_bound (hc : 0 < C) (h : Bound μ s t C c) (hd : UnitPair q r D) :
    ∀ᶠ I : Gen in atTop, ∀ z ∈ q.closed ×ˢ r.closed,
      ‖kern μ s t I z‖ ≤ C * Real.exp (-c*D) := by
  filter_upwards [eventually_ge_atTop ({win q, win r} : Gen)] with I hi z hz
  exact val_bound hc h hd (atom_sub (A:=win q) (hi (by simp)) hz.1)
    (atom_sub (A:=win r) (hi (by simp)) hz.2)

def envelope (C c : ℝ) (z : Plane × Plane) := C * Real.exp (|c| * sep z.1 z.2)

lemma kern_major (hc : 0 < C) (h : Bound μ s t C c) (I : Gen) (z : Plane × Plane) :
    ‖kern μ s t I z‖ ≤ envelope C c z := by
  let A := atom (tag I z.1)
  let B := atom (tag I z.2)
  have hz (a : Plane) : (atom (tag I a)).set.Nonempty → a ∈ (atom (tag I a)).set := by
    rintro ⟨b,hb,hba⟩
    obtain ⟨E,hE⟩ := Set.mem_iUnion.1 hb
    exact mem_atom E.property (by
      simpa [tag,hE] using (congrFun (show tag I b = tag I a from hba) E).symm)
  have he : 0 ≤ envelope C c z := by unfold envelope; positivity
  change ‖val μ s t A B‖ ≤ _
  by_cases hu : Usable A B
  · obtain ⟨q,r,D,hd,ha,hb⟩ := hu
    by_cases hm : A.set.Nonempty ∧ B.set.Nonempty
    · have hl := hd.2.2.2 _ (ha (hz _ hm.1)) _ (hb (hz _ hm.2))
      apply (val_bound hc h hd ha hb).trans
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact Real.exp_le_exp.2 (mul_le_mul (neg_le_abs _) hl (by linarith [hd.2.2.1]) (abs_nonneg _))
    · rw [val, ite_eq_left (show Usable A B from ⟨q,r,D,hd,ha,hb⟩)]
      push Not at hm
      by_cases hx : A.set.Nonempty
      · simpa [hm hx,measureReal_empty] using he
      · simpa [Set.not_nonempty_iff_eq_empty.1 hx,measureReal_empty] using he
  · simp [val,hu,he]

end Debye.Pair
