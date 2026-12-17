import DBLogShift
import DBSourceRep
import DBCircleLimit

/-! Harmonic remainder, realized in the common interior gradient space.
The difference of two concentric averages has identical norm in either
box, hence zero remainder. No pointwise Green function is needed. -/
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section

namespace Debye.Press
open Energy
variable {q : Square} {d a b : ℝ} {x : Plane} {w : Wall}

abbrev Rep (w : Wall) (q : Square) (d : ℝ) (v : Probe → H (energyRegion w q)) :=
  ∀ p, Variation.Represents (vec w q d) (eval w q p) (v p)

lemma neutral_split {D N : Probe → H q.inside}
    (hD : Rep .D q d D) (hN : Rep .N q d N)
    {k : ℕ} (p : Fin k → Probe) (c : Fin k → ℝ)
    (hz : ∑ i,c i * (p i).read q 1 = 0) :
    ‖∑ i,c i • N (p i)‖^2 =
      ‖∑ i,c i • D (p i)‖^2 + ‖∑ i,c i • (N (p i) - D (p i))‖^2 := by
  let A := ∑ i,c i • N (p i)
  let B := ∑ i,c i • D (p i)
  have ha := Variation.Represents.combination (fun i => hN (p i)) c
    (fun s t r b => ⟨comb s t r b,comb_vec _ _ _ _ _⟩)
  have hb := Variation.Represents.combination (fun i => hD (p i)) c
    (fun s t r b => ⟨comb s t r b,comb_vec _ _ _ _ _⟩)
  have hz' : ⟪A - B, B⟫ = 0 := by
    refine closure_minimal (s:=Set.range (vec .D q d)) (t:={v | ⟪A - B,v⟫ = 0})
      ?_ (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hb.1
    rintro _ ⟨u,rfl⟩
    let v : Trial .N q := ⟨u.1,fun h => by cases h⟩
    change ⟪A - B,vec .D q d u⟫ = 0
    erw [inner_sub_left]
    change ⟪A,vec .N q d v⟫ - ⟪B,vec .D q d u⟫ = 0
    erw [ha.2 v,hb.2 u]
    simp only [eval,v,read_offset,mul_sub,Finset.sum_sub_distrib]
    simp_rw [mul_left_comm (c _) (offset _ _ _),
      ← Finset.mul_sum,hz,mul_zero,sub_zero,sub_self]
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at hz'
  simp only [smul_sub, Finset.sum_sub_distrib]
  change ‖A‖^2 = ‖B‖^2 + ‖A-B‖^2
  rw [norm_sub_sq_real]
  linarith

lemma circle_unit (ha : 0 < a) (hx : x ∈ q.core a) :
    (Probe.circle x a).read q 1 = 1 := by
  rw [Probe.read,ite_eq_left ⟨ha,hx⟩]
  exact Real.circleAverage_const 1 _ _

lemma contrast_norm {v : Probe → H (energyRegion w q)} (hd : 0 < d)
    (hv : Rep w q d v) (ha : 0 < a) (hab : a < b) (hx : x ∈ q.core b) :
    ‖v (.circle x a) - v (.circle x b)‖^2 = 2*d*(Real.log b - Real.log a) := by
  have hb := ha.trans hab
  have hy : x ∈ q.core a := (add_lt_add_right hab _).trans
    (show ‖x-q.center‖+b < q.radius from hx)
  have ht : IsLUB (Radial.variational w q d (fun _ => 0)) 0 := by
    simpa [gaussianEnergySet,Radial.variational] using
      (read_lub hd hv (Fin.elim0 : Fin 0 → Probe) Fin.elim0)
  have hs := read_lub hd hv ![.circle x a,.circle x b] ![1,-1]
  have he : gaussianEnergySet w q d ![.circle x a,.circle x b] ![1,-1] =
      Radial.variational w q d (Radial.contrast x x a b) := by
    ext r
    simp only [gaussianEnergySet,Radial.variational,mem_ofPred_eq,Fin.sum_univ_two,
      Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,neg_mul,read_offset,
      circle_unit ha hy,circle_unit hb hx,mul_one]
    simp only [Probe.read, ite_eq_left (And.intro ha hy), ite_eq_left (And.intro hb hx)]
    simp only [Radial.contrast,Radial.mean]
    ring_nf
  rw [he] at hs
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,one_smul,
    neg_smul,← sub_eq_add_neg] at hs
  have h := Radial.shift_lub hd ha hab hx (Radial.affine_contrast x x ha hb)
    (by intro v u t; simp) hs ht (m:=1) (M:=0) (by intro v; simp [Radial.contrast])
    tendsto_const_nhds
  simpa using h

lemma radial_same {D N : Probe → H q.inside}
    (hD : Rep .D q d D) (hN : Rep .N q d N) (hd : 0 < d)
    (ha : 0 < a) (hab : a < b) (hx : x ∈ q.core b) :
    N (.circle x a) - D (.circle x a) = N (.circle x b) - D (.circle x b) := by
  have hy : x ∈ q.core a := (add_lt_add_right hab _).trans
    (show ‖x-q.center‖+b < q.radius from hx)
  have h := neutral_split hD hN ![.circle x a,.circle x b] ![1,-1]
    (by simp [Fin.sum_univ_two,circle_unit ha hy,circle_unit (ha.trans hab) hx])
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,one_smul,
    neg_smul,← sub_eq_add_neg] at h
  erw [contrast_norm hd hN ha hab hx,contrast_norm hd hD ha hab hx,
    left_eq_add, sq_eq_zero_iff, norm_eq_zero,sub_eq_zero] at h
  exact h

theorem shift_exists [MeasurableSpace (H q.inside)] [BorelSpace (H q.inside)]
    {D N : Probe → H q.inside} (hD : Rep .D q d D) (hN : Rep .N q d N) (hd : 0 < d) :
    ∃ h : Plane → H q.inside, Measurable h ∧
      ∀ {x : Plane} {a : ℝ}, 0 < a → x ∈ q.core a →
        h x = N (.circle x a) - D (.circle x a) := by
  classical
  have := second q.inside
  have hE (x : Plane) : ∃ n, x ∉ q.inside ∨ x ∈ q.core (smallRadius n) := by
    by_cases h : x ∈ q.inside
    · have H : ‖x - q.center‖ + 0 < q.radius := by simpa using (show ‖x-q.center‖ < q.radius from h)
      exact ((smallRadius_tendsto.mono_right nhdsWithin_le_nhds).eventually
        (show ∀ᶠ a : ℝ in 𝓝 0, x ∉ q.inside ∨ x ∈ q.core a from
          ((tendsto_const_nhds.add tendsto_id).eventually (gt_mem_nhds H)).mono
            (fun a ha => Or.inr ha))).exists
    exact ⟨0,.inl h⟩
  let j := fun x => Nat.find (hE x)
  have hm : Measurable j := measurable_find hE (fun i =>
    ((isOpen_lt (show Continuous (fun x : Plane => ‖x-q.center‖) by fun_prop)
      continuous_const).measurableSet.compl.union
      (isOpen_lt (show Continuous (fun x : Plane => ‖x-q.center‖ + smallRadius i) by
        fun_prop) continuous_const).measurableSet))
  let f := fun z : Plane × ℕ =>
    N (.circle z.1 (smallRadius z.2)) - D (.circle z.1 (smallRadius z.2))
  have hf : Measurable f := by
    apply measurable_from_prod_countable_left
    intro i
    have hmn : Measurable (fun x => N (.circle x (smallRadius i))) := by
      let : MeasurableSpace (H (energyRegion .N q)) := ‹MeasurableSpace (H q.inside)›
      let : BorelSpace (H (energyRegion .N q)) := ‹BorelSpace (H q.inside)›
      exact read_vector_meas hN _
    have hmd : Measurable (fun x => D (.circle x (smallRadius i))) := by
      let : MeasurableSpace (H (energyRegion .D q)) := ‹MeasurableSpace (H q.inside)›
      let : BorelSpace (H (energyRegion .D q)) := ‹BorelSpace (H q.inside)›
      exact read_vector_meas hD _
    exact hmn.sub hmd
  refine ⟨fun x => f (x,j x),hf.comp (measurable_id.prodMk hm),?_⟩
  intro x a ha hx
  have hi : x ∈ q.inside := by
    change ‖x-q.center‖ < q.radius
    exact (lt_add_of_pos_right _ ha).trans (show ‖x-q.center‖+a < q.radius from hx)
  have hj : x ∈ q.core (smallRadius (j x)) := (Nat.find_spec (hE x)).resolve_left (not_not.mpr hi)
  rcases lt_trichotomy (smallRadius (j x)) a with h | h | h
  · exact radial_same hD hN hd (smallRadius_pos _) h hx
  · subst a; rfl
  · exact (radial_same hD hN hd ha h hj).symm

end Debye.Press
