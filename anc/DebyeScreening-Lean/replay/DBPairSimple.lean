import DBPairLimit

/-! # Borel weights from rectangle tests, with no regularity of the density -/
open MeasureTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Debye.Pair

variable {μ : Law} {s t : Bool} {C c : ℝ} {q r : Square} {D : ℝ}
variable {ρ : Space → ℂ}

def app (w : Weight) (n : ℕ) : SimpleFunc Plane ℂ :=
  SimpleFunc.approxOn w.toFun w.meas Set.univ 0 (Set.mem_univ _) n

lemma app_bound (w : Weight) (n : ℕ) (x : Plane) : ‖app w n x‖ ≤ ‖w x‖ + ‖w x‖ :=
  SimpleFunc.norm_approxOn_zero_le w.meas (Set.mem_univ _) x n

def approxW (w : Weight) (n : ℕ) : Weight where
  toFun := app w n
  bdd := by
    obtain ⟨B,hB⟩ := w.bdd
    exact ⟨B+B,fun x => (app_bound w n x).trans (add_le_add (hB x) (hB x))⟩
  meas := (app w n).measurable
  compact := by
    apply HasCompactSupport.of_support_subset_isCompact w.compact
    intro x hx
    apply subset_tsupport
    intro he
    exact hx (norm_le_zero_iff.1 (by simpa [he] using app_bound w n x))

lemma approx_loc {w : Weight} (hw : w.localTo q) (n : ℕ) : (approxW w n).localTo q := by
  intro x hx
  exact norm_le_zero_iff.1 (by simpa [approxW,hw x hx] using app_bound w n x)

lemma approx_lim (w : Weight) (x : Plane) :
    Tendsto (fun n => approxW w n x) atTop (𝓝 (w x)) :=
  SimpleFunc.tendsto_approxOn w.meas (y₀:=0) (Set.mem_univ _) (by simp)

def slice (q : Square) (w : Weight) (n : ℕ) (i : (app w n).range) : Tile :=
  ⟨q.closed ∩ ((app w n) ⁻¹' {i.val}), (compact q).measurableSet.inter
    ((app w n).measurableSet_fiber _), q.closed,compact q,Set.inter_subset_left⟩

lemma approx_eq {w : Weight} (hw : w.localTo q) (n : ℕ) (x : Plane) :
    approxW w n x = ∑ i : (app w n).range, i.val * chi (slice q w n i) x := by
  rw [sum_eq_single (⟨_, (app w n).mem_range_self x⟩ : (app w n).range)]
  · by_cases hx : x ∈ q.closed
    · simp [approxW,slice,chi,hx]
    · rw [approx_loc hw n x hx]
      simp [slice,chi,hx]
  · intro i _ hi
    have he : app w n x ≠ i.val := fun h => hi (Subtype.ext h.symm)
    simp [slice,chi,he]
  · simp

theorem approx_identity (hw : LocalWeak (kern μ s t) ρ)
    (hc : 0 < C) (h : Bound μ s t C c) (hl : Linear μ) (hd : UnitPair q r D)
    {w u : Weight} (ha : w.localTo q) (hb : u.localTo r) (n : ℕ) :
    cov μ s t (approxW w n) (approxW u n) =
      ∫ z in q.closed ×ˢ r.closed, test (approxW w n) (approxW u n) s t z * ρ z := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact expansion (ρ:=ρ) (A:=slice q w n) (B:=slice r u n)
      (a:=fun i => i.val) (b:=fun j => j.val)
      hl (approx_eq ha n) (approx_eq hb n)
      (fun _ _ => (hw.2 _ ((compact q).prod (compact r))).1.mono_set
        (Set.prod_mono Set.inter_subset_left Set.inter_subset_left))
      (fun _ _ => hw.exact hc h hl hd Set.inter_subset_left Set.inter_subset_left)
  intro z hz
  by_cases hx : z.1 ∈ q.closed
  · have hy : z.2 ∉ r.closed := fun hy => hz ⟨hx,hy⟩
    simp [test,approx_loc hb n _ hy,signed]
  · simp [test,approx_loc ha n _ hx,signed]

lemma int_weight (w : Weight) : Integrable (fun x => ‖w x‖) := by
  apply Integrable.norm
  apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).1
  obtain ⟨B,hB⟩ := w.bdd
  exact IntegrableOn.of_bound (show IsCompact (tsupport w.toFun) from w.compact).measure_lt_top
    w.meas.aestronglyMeasurable B (Eventually.of_forall hB)

def diff (v w : Weight) : Weight where
  toFun := fun x => v x - w x
  meas := v.meas.sub w.meas
  compact := v.compact.sub w.compact
  bdd := by
    obtain ⟨B,hB⟩ := v.bdd
    obtain ⟨A,hA⟩ := w.bdd
    exact ⟨B+A, fun x => (norm_sub_le _ _).trans (add_le_add (hB x) (hA x))⟩

lemma diff_loc {v w : Weight} (hv : v.localTo q) (hw : w.localTo q) :
    (diff v w).localTo q := by
  intro x hx
  simp [diff,hv x hx,hw x hx]

lemma diff_cov (hl : Linear μ) (v w u : Weight) (s t : Bool) :
    cov μ s t (diff v w) u = cov μ s t v u - cov μ s t w u := by
  have e : ∀ x, diff v w x = ∑ i : Fin 2, (![1,-1] : Fin 2 → ℂ) i * (![v,w] : Fin 2 → Weight) i x :=
    fun x => by simp [diff,Fin.sum_univ_two,sub_eq_add_neg]
  rw [hl _ _ _ _ _ _ e]
  cases s <;> simp [Fin.sum_univ_two,signed,sub_eq_add_neg]

def mass (w : Weight) := ∫ x, ‖w x‖

lemma mass_lim (w : Weight) :
    Tendsto (fun n => mass (approxW w n)) atTop (𝓝 (mass w)) := by
  have hi := int_weight w
  exact tendsto_integral_of_dominated_convergence (fun x => ‖w x‖ + ‖w x‖)
    (fun n => (approxW w n).meas.norm.aestronglyMeasurable) (hi.add hi)
    (fun n => Eventually.of_forall fun x => by simpa [approxW] using app_bound w n x)
    (Eventually.of_forall fun x => (approx_lim w x).norm)

lemma mass_diff (w : Weight) :
    Tendsto (fun n => mass (diff (approxW w n) w)) atTop (𝓝 0) := by
  have hi := int_weight w
  have hl (x : Plane) : Tendsto (fun n => ‖diff (approxW w n) w x‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (approx_lim w x)
  have ht := tendsto_integral_of_dominated_convergence
    (F := fun n x => ‖diff (approxW w n) w x‖) (f := fun _ => (0:ℝ))
    (fun x => ‖w x‖ + ‖w x‖ + ‖w x‖)
    (fun n => (diff (approxW w n) w).meas.norm.aestronglyMeasurable) ((hi.add hi).add hi)
    (fun n => Eventually.of_forall fun x => by
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (app_bound w n x) le_rfl))
    (Eventually.of_forall hl)
  simpa only [mass,integral_zero] using ht

theorem approx_cov (h : Bound μ s t C c) (hl : Linear μ) (hd : UnitPair q r D)
    {w u : Weight} (ha : w.localTo q) (hb : u.localTo r) :
    Tendsto (fun n => cov μ s t (approxW w n) (approxW u n)) atTop (𝓝 (cov μ s t w u)) := by
  let K := C * Real.exp (-c * D)
  have h1 : Tendsto (fun n => cov μ s t (diff (approxW w n) w) (approxW u n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a:=fun n => K * mass (diff (approxW w n) w) * mass (approxW u n))
      (fun n => h _ _ _ hd _ _ (diff_loc (approx_loc ha n) ha) (approx_loc hb n)) ?_
    simpa using ((mass_diff w).const_mul K).mul (mass_lim u)
  have h2 : Tendsto (fun n => cov μ s t w (diff (approxW u n) u)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a:=fun n => K * mass w * mass (diff (approxW u n) u))
      (fun n => h _ _ _ hd _ _ ha (diff_loc (approx_loc hb n) hb)) ?_
    simpa using (mass_diff u).const_mul (K * mass w)
  have ht := (h1.add h2).add_const (cov μ s t w u)
  rw [add_zero,zero_add] at ht
  apply ht.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [diff_cov hl,swap μ s t w (diff _ _),diff_cov hl,swap μ t s (approxW u n) w,swap μ t s u w]
  ring

end Debye.Pair
