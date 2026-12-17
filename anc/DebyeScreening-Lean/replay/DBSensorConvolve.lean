import DBSensorGauge
import DBSensorCovariance
open Finset MeasureTheory
noncomputable section
namespace Debye.Sensor
open Grid

lemma flip_push {X Y V W R A : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace V] [MeasurableSpace W] [MeasurableSpace R] [MeasurableSpace A]
    (μ : Measure X) (ν : Measure Y) (ζ : Measure V)
    [SFinite μ] [SFinite ν] [SFinite ζ]
    (f : X × V → W) (g : Y → R) (h : X × Y → A)
    {B : Type} [MeasurableSpace B] (u : W × R → B) (v : A × V → B)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hu : Measurable u) (hv : Measurable v)
    (he : ∀ x y t, u (f (x,t),g y) = v (h (x,y),t)) :
    (((μ.prod ζ).map f).prod (ν.map g)).map u = (((μ.prod ν).map h).prod ζ).map v := by
  have h1 := measurePreserving_prodAssoc μ ζ ν
  have hs : MeasurePreserving Prod.swap (ζ.prod ν) (ν.prod ζ) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  have h2 := (MeasurePreserving.id μ).prod hs
  have h3 := MeasurePreserving.symm _ (measurePreserving_prodAssoc μ ν ζ)
  have h4 := (show MeasurePreserving h (μ.prod ν) ((μ.prod ν).map h) from ⟨hh,rfl⟩).prod
    (MeasurePreserving.id ζ)
  have hp := h4.comp (h3.comp (h2.comp h1))
  rw [Measure.map_prod_map _ _ hf hg,Measure.map_map hu (hf.prodMap hg),
    ←hp.map_eq, Measure.map_map hv hp.measurable]
  apply congrArg (fun k => Measure.map k _)
  exact funext fun z => he z.1.1 z.2 z.1.2

variable {J ι : Type} [Fintype J] [Fintype ι] {n : ℕ}

def expand (P : Measure (J → ℝ)) :=
  (P.prod angleLaw).map (fun z => fun i => z.1 i + z.2)

instance expand_prob (P : Measure (J → ℝ)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (expand P) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

def flattenShift (z : ℝ) (x : (Idx J ι → ℝ) × ℝ) : Payload J ι :=
  ((unpack x.1).1 + z * x.2, fun j i => (unpack x.1).2 j i + x.2)

omit [Fintype J] [Fintype ι] in
lemma flatten_cont (z : ℝ) : Continuous (flattenShift (J:=J) (ι:=ι) z) := by
  unfold flattenShift unpack; fun_prop

lemma tap_push (e : J × ι ↪ Site n) (u : Heights n) (C : Observable (Site n))
    (p : Site n) {d : ℝ} (hd : 0 < d) (ξ : Measure (Idx J ι → ℝ)) [IsProbabilityMeasure ξ] :
    ((carrier p d C).prod (ξ.map unpack)).map (tapX e u) =
      (((((anchor p d).law.map (fineCode e u C)).prod ξ).map
        (fun z => z.1 + z.2)).prod angleLaw).map (flattenShift (∑ i,u i)) := by
  have hm := (fineCode e u C).continuous_of_finiteDimensional.measurable
  have hd' := (anchor p d).prob (anchored p d hd)
  have hg : Measurable (fun z : Heights n × (Idx J ι → ℝ) => fineCode e u C z.1 + z.2) :=
    (hm.comp measurable_fst).add measurable_snd
  have he : (((anchor p d).law.map (fineCode e u C)).prod ξ).map (fun z => z.1 + z.2) =
      ((anchor p d).law.prod ξ).map (fun z => fineCode e u C z.1 + z.2) := by
    have hp := (show MeasurePreserving (fineCode e u C) (anchor p d).law
      ((anchor p d).law.map (fineCode e u C)) from ⟨hm,rfl⟩).prod (MeasurePreserving.id ξ)
    rw [←hp.map_eq,Measure.map_map (by fun_prop) hp.measurable]
    rfl
  rw [he]
  apply flip_push _ _ _ _ _ _ _ _ (reroot_ct C).measurable
    unpack_cont.measurable hg (tapX_meas e u) (flatten_cont _).measurable
  intro x y t
  have h₁ : unpack (fineCode e u C x + y) = unpack (fineCode e u C x) + unpack y := rfl
  unfold tapX flattenShift
  simp only [h₁,unpack_fine,Prod.fst_add,Prod.snd_add]
  refine Prod.ext ?_ ?_
  · simp only [fieldSum,reroot,mul_add,sum_add_distrib,←sum_mul]; ring
  · ext
    simp only [Pi.add_apply,reroot,tap]; ring

variable [DecidableEq J]

lemma packet_push (T : Observable J) (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (P : Measure (J → ℝ)) [IsProbabilityMeasure P] :
    packet T (fun _ => μ) (expand P) =
       (((P.prod (Measure.pi fun _ : J => μ)).map (produce (centre T) wing)).prod angleLaw).map
         (flattenShift (T (fun _ => 1))) := by
  unfold packet expand
  let Q := Measure.pi fun _ : J => μ
  have he : Q.map id = Q := Measure.map_id
  refine Eq.trans ?_ (flip_push P Q angleLaw (fun z i => z.1 i + z.2) id
     (produce (centre T) wing) (fun z => (T z.1,send z.1 z.2)) (flattenShift (T (fun _ => 1)))
     (by fun_prop) measurable_id (produce_cont _ _).measurable
     (by have := T.continuous_of_finiteDimensional; unfold send; fun_prop)
     (flatten_cont _).measurable ?_)
  · rw [he]
  intro x y t
  unfold flattenShift
  rw [unpack_produce]
  refine Prod.ext ?_ ?_
  · have h : (fun i => x i + t) = x + t • fun _ => (1:ℝ) := by ext; simp
    simp [h,mul_comm]
  · ext
    simp only [send,id_eq]; ring

theorem dominates_patch (e : J × ι ↪ Site n) (u : Heights n) (C : Observable (Site n))
    (p : Site n) {d : ℝ} (hd : 0 < d)
    (T : Observable J) (hu : ∑ i, u i = T (fun _ => 1))
    {P : Measure (J → ℝ)} [IsProbabilityMeasure P] {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
    {A : Order.CovOp J} {B : Order.CovOp ι}
    (ha : Order.Centred P A) (hb : Order.Centred μ B)
    (sa : Order.Sym A) (sb : Order.Sym B)
    (hl : LiftOrder (anchor p d) T e u C A B) :
    Gauged e u C (packet T (fun _ => μ) (expand P)) p d := by
  obtain ⟨ξ,hξ,he⟩ := joint_dominate _ (anchored p d hd) T e u C ha hb sa sb hl
  refine ⟨ξ.map unpack,(Measure.isProbabilityMeasure_map_iff unpack_cont.aemeasurable).2 hξ,?_⟩
  rw [tap_push e u C p hd ξ,packet_push,hu,←he]
  rfl

end Debye.Sensor

