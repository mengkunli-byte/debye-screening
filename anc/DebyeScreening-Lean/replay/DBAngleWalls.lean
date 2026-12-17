import DBAngleProfile

/-! Comparisons at positive activity, without a support restriction on the
same vessel, including real neutral phases. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Debye
open Angular
variable {d z : ℝ} {ν : Family} {Z : Partitions} {Q : Square} {k : ℕ}

lemma Angular.Drive.full_nonneg (Q : Square) (hz : 0 < z) (y : Plane) :
    0 ≤ (Drive.full Q z).signal y := by
  simp only [Drive.full,Drive.single,Drive.signal,zero_mul,add_zero]
  exact mul_nonneg hz.le ((Drive.win Q) y).2

lemma finiteFamily.compare (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1)
    (hz : 0 < z) {b c : Wall} (hbc : Cuts b Q c Q)
    (s : Fin k → Bool) (w : Fin k → Weight) (hw : ∀ i,Marks.Positive (w i)) :
    Marks.mean s w (ν b Q) ≤ Marks.mean s w (ν c Q) := by
  obtain ⟨ρ,h,_,_,e⟩ := (hf b Q).raw
  obtain ⟨τ,j,_,_,e'⟩ := (hf c Q).raw
  rw [e,e',←Drive.run_single ρ z (Drive.win Q),←Drive.run_single τ z (Drive.win Q)]
  exact Drive.compare h j hd hd1 hbc (fun y => (abs_of_nonneg
    (Drive.full_nonneg Q hz y)).le) s w hw

theorem finiteFamily.order_walls (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1)
    (hz : 0 < z) (Q : Square) (b : Wall)
    (s : Fin k → Bool) (w : Fin k → Weight) (hw : ∀ i,Marks.Positive (w i)) :
    Marks.mean s w (ν .N Q) ≤ Marks.mean s w (ν b Q) ∧
      Marks.mean s w (ν b Q) ≤ Marks.mean s w (ν .D Q) :=
  ⟨hf.compare hd hd1 hz (Cuts.free b Q) s w hw,
    hf.compare hd hd1 hz (Cuts.ground b Q) s w hw⟩

theorem finiteFamily.angle (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1)
    (hz : 0 < z) (Q : Square) (b : Wall)
    (f : Test) (h : neutral f) (hs : tsupport f.1 ⊆ Q.inside) :
    (∫ a,deficit f a ∂ν b Q) ≤ ∫ a,deficit f a ∂ν .N Q := by
  obtain ⟨ρ,hr,_,_,e⟩ := (hf .N Q).raw
  obtain ⟨τ,j,_,_,e'⟩ := (hf b Q).raw
  rw [e,e',←Drive.run_single ρ z (Drive.win Q),←Drive.run_single τ z (Drive.win Q)]
  exact Drive.neutral hr j hd hd1 (Cuts.free b Q) (Drive.full_nonneg Q hz) f h hs

theorem finiteFamily.insert_order (hf : finiteFamily d z ν Z) (hd : 0 < d) (hd1 : d < 1)
    (Q : Square) (s : Fin k → Bool) (w : Fin k → Weight) (hw : ∀ i,Marks.Positive (w i))
    {v : Weight} (hv : Marks.Positive v) {r : ℝ} (h : ∀ y, y ∈ Q.inside → r * (v y).re ≤ z)
    (hs : ∀ y,y ∉ Q.inside → v y = 0) :
    Marks.mean s w ((ν .N Q).tilted (perturbVertex (-r) v)) ≤
      Marks.mean s w ((ν .D Q).tilted (perturbVertex (-r) v)) := by
  obtain ⟨ρ,hr,_,_,e⟩ := (hf .N Q).raw
  obtain ⟨τ,j,_,_,e'⟩ := (hf .D Q).raw
  rw [e,e']
  let P : Drive := ⟨z,Q.window,-r,v,Drive.win Q,hv⟩
  refine Drive.compare (P:=P) (U:=P) hr j hd hd1 (Cuts.free ..) (fun y => ?_) s w hw
  apply (abs_of_nonneg _).le
  by_cases hy : y ∈ Q.inside
  · simp [P,Drive.signal,Square.window,hy]
    linarith [h y hy]
  · simp [P,Drive.signal,Square.window,hy,hs y hy]

end Debye
