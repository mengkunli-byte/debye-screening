import DBFreeStrip
import DBWindCover
import DBRoom
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Cross
open Grid Pins Pins.Reindex
variable {m n R N d : ℕ} {β A r K : ℝ} {C : RealBox (Site d)}
    {T H O V J : Finset (Site m)} {f : Heights d → ℝ} {x : Cell}

lemma reach_p (p : Site m) (E : Set (Site m)) (h : E.Nonempty)
    (he : ∀ e ∈ bonds m, e.1 ∈ E ↔ e.2 ∈ E) : p ∈ E := by
  obtain ⟨i,hi,hi'⟩ := (anchored p 1 zero_lt_one).2.2 E h he
  by_cases h : i = p
  · exact h ▸ hi
  simp [anchor,h] at hi'

lemma free_admit (hd : 0 < β) (A : ℝ) (T : Finset (Site m)) (ht : T.Nonempty) :
    Admits (box m β A 0 .N) Tᶜ := by
  refine ⟨show 0 < stiffness β from by unfold stiffness; positivity,fun i => by simp [box],?_⟩
  intro E h he hh
  obtain ⟨p,hp⟩ := ht
  exact (mem_compl.mp (he (reach_p p E h hh)) hp).elim

def periodBox (p : Site m) (hd : 0 < β) (ha : 0 ≤ A) : Vessel (Site m) :=
  ⟨box m β A 0 .N,fun _ => ha,free_admit hd A,stripZ p β A,stripZ_pos p hd ha⟩

variable {κ : Type} [Fintype κ] (Q : Quilt (Site d) κ)
    (e : Site m ↪ Site d) {i : κ} {p : Site m}

lemma send_gate (f : Heights d → ℝ) (p : Site m) (x : Heights m) :
    Pins.gate (e p) f (send e x) = (strip p).indicator (f ∘ placed e) x := by
  simp only [Pins.gate,Set.indicator_apply,Set.mem_ofPred_eq,send_at,strip]
  rfl

lemma island_fee (hd : 0 < β) (ha : 0 ≤ A)
    (hm : Match e C (box m β A 0 .N))
    (hD : Q.D i = univ.map e) (hc : Q.p i = e p) (hr : 0 ≤ r) (ht : p ∈ T)
    (hf : TestOn f (T.map e))
    (hp : ∀ (x y : Heights d) (k : ℤ),
      (∀ j ∈ T.map e,y j=x j+2*Real.pi*(k:ℝ)) → f y = f x) :
    windBill (Q.cut C r) (univ.map e) (T.map e) (Pins.gate (e p) f) ≤
      stripZ p β A * (∫ x,f x ∂(freeLaw p β A).map (placed e)) /
        fibre (box m β A 0 .N) Tᶜ 0 := by
  have hper (x : Heights m) (k : ℤ) :
      (f ∘ placed e) (fun j => x j + 2*Real.pi*k) = (f ∘ placed e) x := by
    apply hp _ _ k
    intro j hj
    obtain ⟨u,_,rfl⟩ := mem_map.mp hj
    rw [placed_at,placed_at]
  have hg : Measurable (f ∘ placed e) := hf.me.comp (placed_meas e)
  have hb (x : Heights m) : 0 ≤ (f ∘ placed e) x ∧ (f ∘ placed e) x ≤ 1 := ⟨hf.lo _,hf.hi _⟩
  have ht' := (strip_eval p hd ha _ hg hper hb)
  have hi : IntegrableOn (fun x => (box m β A 0 .N).weight x * (f ∘ placed e) x)
      (strip p) :=
    RealBox.bounded_product (strip_int p hd ha) hg (fun x => by
      rw [abs_of_nonneg (hb x).1]; exact (hb x).2)
  have hi' := hi.integrable_indicator (strip_meas p)
  rw [integral_map (placed_meas e).aemeasurable hf.me.aestronglyMeasurable]
  change _ ≤ stripZ p β A * (∫ x,(f ∘ placed e) x ∂freeLaw p β A) / _
  rw [←ht',←integral_indicator (strip_meas p)]
  have he : (strip p).indicator (fun x => (box m β A 0 .N).weight x * (f ∘ placed e) x) =
      fun x => (box m β A 0 .N).weight x * Pins.gate (e p) f (send e x) := by
    funext x
    rw [send_gate e f p x]
    by_cases hx : x∈strip p <;> simp [Set.indicator,hx]
  rw [he] at hi' ⊢
  exact Q.cap e hm hD hc (by ext; simp [box]) hr (free_admit hd A T ⟨_,ht⟩)
    (fun _ => ha) ht (hf.gate (mem_map_of_mem _ ht)).lo hi'

end Debye.Cross
