import DBSensorTransfer

/-! A product of possibly singular Gaussian blocks. The independent
blocks enter through arbitrary linear maps; only the assembled covariance
is compared. -/
noncomputable section
open Finset MeasureTheory
namespace Debye.Sensor

variable {M J ι : Type} [Fintype M] [Fintype J] [Fintype ι]

def jointCov (X : (J → ℝ) →ₗ[ℝ] (M → ℝ))
    (Y : J → (ι → ℝ) →ₗ[ℝ] (M → ℝ))
    (A : Order.CovOp J) (B : Order.CovOp ι) : Order.CovOp M :=
  Order.project A X + ∑ j, Order.project B (Y j)

def produce (X : (J → ℝ) →ₗ[ℝ] (M → ℝ))
    (Y : J → (ι → ℝ) →ₗ[ℝ] (M → ℝ)) (p : (J → ℝ) × Cells J ι) :=
  X p.1 + ∑ j, Y j (p.2 j)

variable (X : (J → ℝ) →ₗ[ℝ] (M → ℝ))
    (Y : J → (ι → ℝ) →ₗ[ℝ] (M → ℝ))
    {A : Order.CovOp J} {B : Order.CovOp ι}

omit [Fintype M] in
lemma produce_cont : Continuous (produce X Y) := by
  unfold produce
  have hx := X.continuous_of_finiteDimensional
  have hy (j) := (Y j).continuous_of_finiteDimensional
  exact (hx.comp continuous_fst).add (continuous_finsetSum _
    fun j _ => (hy j).comp ((continuous_apply j).comp continuous_snd))

lemma joint_sym (ha : Order.Sym A) (hb : Order.Sym B) :
    Order.Sym (jointCov X Y A B) := by
  intro f g
  simp only [jointCov,LinearMap.add_apply, LinearMap.sum_apply,map_add,map_sum]
  exact congrArg₂ (· + ·) (Order.project_sym ha X f g)
    (sum_congr rfl fun j _ => Order.project_sym hb (Y j) f g)

lemma joint_quad (f : Observable M) :
    f (jointCov X Y A B f) = (f.comp X) (A (f.comp X)) +
      ∑ j, (f.comp (Y j)) (B (f.comp (Y j))) := by
  simp only [jointCov,LinearMap.add_apply,LinearMap.sum_apply,map_add,map_sum]
  rfl

lemma phase_sum {U : Type} (s : Finset U) (y : U → ℝ) :
    phase (∑ i ∈ s, y i) = ∏ i ∈ s, phase (y i) := by
  simp [phase,mul_sum,Complex.exp_sum]

theorem joint_centred {P : Measure (J → ℝ)} [IsProbabilityMeasure P]
    {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
    (ha : Order.Centred P A) (hb : Order.Centred μ B) :
    Order.Centred ((P.prod (Measure.pi fun _ : J => μ)).map (produce X Y)) (jointCov X Y A B) := by
  intro f
  have hf : Continuous (fun z => phase (f z)) := by
    have := f.continuous_of_finiteDimensional
    unfold phase; fun_prop
  rw [integral_map (produce_cont X Y).measurable.aemeasurable hf.aestronglyMeasurable]
  let g := f.comp X
  let h := fun j => f.comp (Y j)
  have e (z : (J → ℝ) × Cells J ι) :
      phase (f (produce X Y z)) = phase (g z.1) * ∏ j, phase (h j (z.2 j)) := by
    unfold produce
    rw [map_add,map_sum]
    rw [show ∀ u v, phase (u+v) = phase u * phase v from fun u v => by
      simp [phase,mul_add,Complex.exp_add],phase_sum]
    rfl
  simp_rw [e]
  rw [integral_prod_mul (fun x => phase (g x)) (fun z : Cells J ι => ∏ j, phase (h j (z j))),
    integral_fintype_prod_eq_prod (fun j y => phase (h j y)),ha g]
  simp only [joint_quad, neg_add, add_div, ←sum_neg_distrib, sum_div,Real.exp_add,Real.exp_sum,
    Complex.ofReal_mul,Complex.ofReal_prod]
  exact congrArg (fun x : ℂ => (Real.exp (-g (A g)/2):ℂ) * x)
    (prod_congr rfl fun j _ => hb (h j))

abbrev Idx (J ι : Type) := Option (J × ι)
def unpack (w : Idx J ι → ℝ) : Payload J ι := (w none, fun j i => w (some (j,i)))

def centre (T : Observable J) : (J → ℝ) →ₗ[ℝ] (Idx J ι → ℝ) :=
  LinearMap.pi (fun o => match o with | none => T | some (j,_) => LinearMap.proj j)

def wing [DecidableEq J] (j : J) : (ι → ℝ) →ₗ[ℝ] (Idx J ι → ℝ) :=
  LinearMap.pi (fun o => match o with
  | none => 0
  | some (k,i) => if k=j then LinearMap.proj i else 0)

variable [DecidableEq J]

omit [Fintype ι] in
lemma unpack_produce (T : Observable J) (z : (J → ℝ) × Cells J ι) :
    unpack (produce (centre T) wing z) = (T z.1, send z.1 z.2) := by
  ext
  · simp [unpack,produce,centre,wing,Finset.sum_apply]
  · rename_i j i
    simp [unpack,produce,centre,wing,Finset.sum_apply,send]
    rw [sum_eq_single j]
    · simp
    · intro k _ h
      simp [Ne.symm h]
    · simp

omit [Fintype ι] [Fintype J] [DecidableEq J] in
lemma unpack_inj : Function.Injective (@unpack J ι) := by
  intro a b h
  funext i
  cases i with
  | none => exact congrArg Prod.fst h
  | some i => exact congrArg (fun z : Payload J ι => z.2 i.1 i.2) h

omit [Fintype ι] [Fintype J] [DecidableEq J] in
lemma unpack_cont : Continuous (@unpack J ι) := by unfold unpack; fun_prop

variable {n : ℕ}

def fineCode (e : J × ι ↪ Grid.Site n) (u : Grid.Heights n)
    (C : Observable (Grid.Site n)) :
    Grid.Heights n →ₗ[ℝ] (Idx J ι → ℝ) :=
  LinearMap.pi (fun o => match o with
    | none => (RealBox.source u) - (∑ i, u i) • C
    | some ji => LinearMap.proj (e ji) - C)

omit [Fintype ι] [Fintype J] [DecidableEq J] in
lemma unpack_fine (e : J × ι ↪ Grid.Site n) (u : Grid.Heights n) (C : Observable (Grid.Site n))
    (x : Grid.Heights n) :
    unpack (fineCode e u C x) = (fieldSum u (fun i => x i - C x),
      tap e (fun i => x i - C x)) := by
  refine Prod.ext ?_ rfl
  simp only [unpack,fineCode,LinearMap.pi_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,RealBox.source_apply,fieldSum,
    sum_mul,mul_sub,sum_sub_distrib]

def LiftOrder (B₀ : RealBox (Grid.Site n)) (T : Observable J)
    (e : J × ι ↪ Grid.Site n) (u : Grid.Heights n) (C : Observable (Grid.Site n))
    (A : Order.CovOp J) (B : Order.CovOp ι) : Prop :=
  ∀ f : Observable (Idx J ι), ∀ x : Grid.Heights n,
    2*f (fineCode e u C x)-B₀.q x ≤ f (jointCov (centre T) wing A B f)

theorem joint_dominate (B₀ : RealBox (Grid.Site n)) (h₀ : B₀.Grounded)
    (T : Observable J) (e : J × ι ↪ Grid.Site n) (u : Grid.Heights n) (C : Observable (Grid.Site n))
    {P : Measure (J → ℝ)} [IsProbabilityMeasure P] {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
    (ha : Order.Centred P A) (hb : Order.Centred μ B)
    (sa : Order.Sym A) (sb : Order.Sym B)
    (hl : LiftOrder B₀ T e u C A B) :
    ∃ ξ : Measure (Idx J ι → ℝ), IsProbabilityMeasure ξ ∧
      ((B₀.bare.law.map (fineCode e u C)).prod ξ).map (fun p => p.1 + p.2) =
        (P.prod (Measure.pi fun _ : J => μ)).map (produce (centre T) wing) := by
  have ip := B₀.bare.prob h₀
  have := (Measure.isProbabilityMeasure_map_iff
    (fineCode e u C).continuous_of_finiteDimensional.measurable.aemeasurable (μ:=B₀.bare.law)).2 ip
  have := (Measure.isProbabilityMeasure_map_iff
    (produce_cont (centre T) wing).measurable.aemeasurable
    (μ:=P.prod (Measure.pi fun _ : J => μ))).2 inferInstance
  refine Order.compare (Order.project_law (Order.inv_law h₀) (fineCode e u C))
    (joint_centred _ _ ha hb) (Order.project_sym (Order.inv_sym h₀) _) (joint_sym _ _ sa sb) ?_
  intro f
  change (f.comp (fineCode e u C)) (Order.inv B₀ h₀ (f.comp (fineCode e u C))) ≤ _
  rw [Order.inv_eq]
  apply (B₀.dualVar_isLUB h₀ (f.comp (fineCode e u C))).2
  rintro _ ⟨x,rfl⟩
  exact hl f x

end Debye.Sensor

