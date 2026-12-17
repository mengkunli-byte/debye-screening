import DBNearLog
open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
noncomputable section
namespace Debye.Order
variable {ι:Type} [Fintype ι] {μ : Measure (ι→ℝ)} [IsProbabilityMeasure μ] {C:CovOp ι}

def ofK (K:ι→ι→ℝ) : CovOp ι :=
  { toFun := fun v i => v (K i)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

lemma ofK_apply (K:ι→ι→ℝ) (f g:Sensor.Observable ι) [DecidableEq ι] :
    f (ofK K g) = ∑i,∑j,f ((Pi.basisFun ℝ ι) i)*g ((Pi.basisFun ℝ ι) j)*K i j := by
  rw [f_basis f]
  apply sum_congr rfl
  intro i _
  change _ * g (K i) = _
  rw [f_basis g (K i)]
  simp [mul_sum,mul_assoc]

lemma ofK_sym {K:ι→ι→ℝ} (h:∀i j,K i j=K j i) : Sym (ofK K) := by
  classical
  intro f g
  rw [ofK_apply, ofK_apply, sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [h j i,mul_comm (f _) (g _)]

lemma Centred.cross (h:Centred μ C) (hc:∀ f : Sensor.Observable ι,0 ≤ f (C f))
    (hs:Sym C) (u v:StrongDual ℝ (ι → ℝ)) :
    cov[⇑u,⇑v;μ] = u (C v.toLinearMap) := by
  have := h.gauss hc
  have he := h.var hc (u+v)
  change Var[⇑u+⇑v;μ] = (u+v) (C (u.toLinearMap + v.toLinearMap)) at he
  rw [variance_add (IsGaussian.memLp_dual μ u 2 (by simp))
    (IsGaussian.memLp_dual μ v 2 (by simp)),h.var hc u,h.var hc v] at he
  rw [map_add,map_add,add_apply,add_apply] at he
  have hi : v (C u.toLinearMap) = u (C v.toLinearMap) :=
    hs v.toLinearMap u.toLinearMap
  linarith

end Debye.Order

namespace Debye.Grid
variable {n m : ℕ} {d σ e:ℝ}

def logArray (m:ℕ) (d e:ℝ) (i j : Site m) :=
   Recovery.logKernel (2*d) e 1 (Recovery.grid 1 _ i) (Recovery.grid 1 _ j)
def patchMap (T:Site m ↪ Site n) : Heights n →ₗ[ℝ] Heights m :=
  LinearMap.pi (fun i => LinearMap.proj (T i))
def gauge (o:Site m) : Heights m →ₗ[ℝ] Heights m :=
  LinearMap.pi (fun i => (LinearMap.proj i:Sensor.Observable (Site m)) - LinearMap.proj o)

lemma gauge_total (o:Site m) (f:Sensor.Observable (Site m)) :
    ∑i,(f.comp (gauge o)) ((Pi.basisFun ℝ _) i)=0 := by
  have he := Order.f_basis (f.comp (gauge o)) (fun _=>1)
  have hg : gauge o (fun _=>1)=0 := by ext; simp [gauge]
  rw [LinearMap.comp_apply,hg,map_zero] at he
  simpa using he.symm

lemma patch_extend (T:Site m ↪ Site n) (f:Sensor.Observable (Site m)) :
    f.comp (patchMap T) = RealBox.source (Order.ext T fun i => f ((Pi.basisFun ℝ _) i)) := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, RealBox.source_apply, Order.ext_sum, Order.f_basis f]
  rfl

def logOp (o:Site m) (d e:ℝ) := Order.project (Order.ofK (logArray m d e)) (gauge o)

lemma logOp_sym (o:Site m) (d e:ℝ) : Order.Sym (logOp o d e) := by
  apply Order.project_sym
  apply Order.ofK_sym
  intro i j
  simp only [logArray, Recovery.logKernel, Recovery.distH,norm_sub_rev
    (Recovery.grid 1 m i) (Recovery.grid 1 m j),eq_comm (a:=Recovery.grid 1 m i)]

lemma logOp_value (o:Site m) (d e:ℝ) (f:Sensor.Observable (Site m)) :
    f (logOp o d e f) =
    logForm d e (fun i => f (gauge o ((Pi.basisFun ℝ (Site m)) i))) :=
  Order.ofK_apply (logArray m d e) (f.comp (gauge o)) (f.comp (gauge o))

def cloudField (m:ℕ) : Recovery.Plane → StrongDual ℝ (Heights (4*m)) :=
  Function.extend (Recovery.grid 1 (4*m)) (fun i => ContinuousLinearMap.proj i) 0

lemma cloudField_grid (i:Site (4*m)) : cloudField m (Recovery.grid 1 _ i) =
    ContinuousLinearMap.proj i := (rec_injective _).extend_apply _ _ i

lemma cloud_cross (o:Site m) (d e:ℝ) (a b x y:Site m) :
    let δ (i j:Site m) : StrongDual ℝ (Heights m) :=
      (ContinuousLinearMap.proj i:StrongDual ℝ (Heights m)) - ContinuousLinearMap.proj j
    δ b a (logOp o d e (δ y x).toLinearMap) =
      logArray m d e a x-logArray m d e a y-(logArray m d e b x-logArray m d e b y) := by
  let K := logArray m d e
  let w : Heights m := fun i => (K i y-K i o)-(K i x-K i o)
  change (w b-w o)-(w a-w o) = _
  dsimp [w,K]
  ring

lemma cloud_exact {μ:Measure (Heights (4*m))} [IsProbabilityMeasure μ]
    (o:Site (4*m)) (h:Order.Centred μ (logOp o d e))
    (hc:∀f:Sensor.Observable (Site (4*m)), 0≤f (logOp o d e f)) :
    Recovery.LogCloud μ (cloudField m) m (2*d) e := by
  constructor
  · rintro a ⟨i,rfl⟩ b ⟨j,rfl⟩
    exact h.mean hc _
  · rintro a ⟨i,rfl⟩ b ⟨j,rfl⟩ x ⟨l,rfl⟩ y ⟨k,rfl⟩
    rw [h.cross hc (logOp_sym _ _ _),cloudField_grid,cloudField_grid,cloudField_grid,cloudField_grid]
    exact cloud_cross o d e i j l k

def CloudBound (d e:ℝ) (T:Site m ↪ Site n) (C:Order.CovOp (Site n)) :=
   ∀v:Heights m,(∑i,v i)=0 →
          (RealBox.source v) (C (RealBox.source (Order.ext T v)) ∘ T) ≤ logForm d e v

lemma CloudBound.order {C:Order.CovOp (Site n)} {T:Site m ↪ Site n}
    (h:CloudBound d e T C) (o:Site m) (f:Sensor.Observable (Site m)) :
   f (Order.project C ((gauge o).comp (patchMap T)) f) ≤ f (logOp o d e f) := by
  rw [logOp_value]
  let u := f.comp (gauge o)
  let v := fun i => u ((Pi.basisFun ℝ _) i)
  change (u.comp (patchMap T)) (C (u.comp (patchMap T))) ≤ logForm d e v
  have he := h v (gauge_total o f)
  rw [←show u=RealBox.source v from Order.f_source u] at he
  rw [show u.comp (patchMap T)=RealBox.source (Order.ext T v) from patch_extend T u]
  have hh := Order.f_basis u
  rw [RealBox.source_apply,Order.ext_sum]
  rw [hh] at he
  exact he

lemma wave_sym (b:Site n) {d:ℝ} (hd:0<d) (σ:ℝ) : Order.Sym (waveCov b hd σ) := by
  intro f g
  simp only [waveCov,LinearMap.add_apply,map_add,Order.inv_sym (anchored b d hd) f g,
    iso_pair, mul_comm (g _) (f _)]

theorem CloudBound.enlarge {d₀:ℝ} {b:Site n} {hd:0<d₀} {T:Site (4*m) ↪ Site n}
    (h:CloudBound d e T (waveCov b hd σ)) (o:Site (4*m)) (hσ:0≤σ) :
   ∃ ξ:Measure (Heights (4*m)), IsProbabilityMeasure ξ ∧
     let ν := ((waveGaussian b hd σ).prod ξ).map fun p =>
       (gauge o) (patchMap T p.1) + p.2
     IsGaussian ν ∧ Recovery.LogCloud ν (cloudField m) m (2*d) e := by
  let U := (gauge o).comp (patchMap T)
  let C := logOp o d e
  have : IsProbabilityMeasure (waveGaussian b hd σ) := Order.geom_prob _
  have : IsProbabilityMeasure ((waveGaussian b hd σ).map U) :=
     (Measure.isProbabilityMeasure_map_iff U.continuous_of_finiteDimensional.aemeasurable).mpr inferInstance
  have hc (f:Sensor.Observable (Site (4*m))) : 0≤f (C f) :=
    (wave_pos b hd hσ (f.comp U)).trans (h.order o f)
  have hs := logOp_sym o d e
  have := Order.geom_prob C
  have he := Order.geom_law C hs hc
  obtain ⟨ξ,hξ,hξ'⟩ := Order.compare (Order.project_law (wave_signal b hd hσ) U)
    he (Order.project_sym (wave_sym b hd σ) U) hs (h.order o)
  refine ⟨ξ,hξ,?_⟩
  have hx : ((waveGaussian b hd σ).prod ξ).map (fun p => U p.1 + p.2) = Order.geom C := by
    have hx := Measure.map_prod_map (waveGaussian b hd σ) ξ U.continuous_of_finiteDimensional.measurable measurable_id
    rw [Measure.map_id] at hx
    rw [←hξ',hx,Measure.map_map (by fun_prop)
      (U.continuous_of_finiteDimensional.measurable.prodMap measurable_id)]
    rfl
  change IsGaussian (((waveGaussian b hd σ).prod ξ).map (fun p => U p.1 + p.2)) ∧ _
  change _ ∧ Recovery.LogCloud (((waveGaussian b hd σ).prod ξ).map (fun p => U p.1 + p.2)) _ _ _ _
  rw [hx]
  exact ⟨he.gauss hc,cloud_exact o he hc⟩

end Debye.Grid

