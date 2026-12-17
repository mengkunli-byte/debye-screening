import DBAngleFold

open MeasureTheory Finset
noncomputable section
namespace Debye.Grid

variable {ι : Type} [Fintype ι] {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
    {A : Order.CovOp ι}

def mix (x : (ι → ℝ) × (ι → ℝ)) :=
  (Real.sqrt (1/2) • x.1 + Real.sqrt (1/2) • x.2,Real.sqrt (1/2) • x.1 - Real.sqrt (1/2) • x.2)

omit [Fintype ι] in
lemma mix_meas : Measurable (mix (ι:=ι)) := by unfold mix; fun_prop

lemma gaussian_mix (h : Order.Centred μ A) :
    MeasurePreserving mix (μ.prod μ) (μ.prod μ) := by
  refine ⟨mix_meas, Measure.ext_of_charFunDual ?_⟩
  funext f
  let p := f.toLinearMap.comp (LinearMap.inl ℝ (ι→ℝ) (ι→ℝ))
  let q := f.toLinearMap.comp (LinearMap.inr ℝ (ι→ℝ) (ι→ℝ))
  let c := Real.sqrt (1/2)
  let u := c • (p+q)
  let v := c • (p-q)
  have pp (x : (ι → ℝ) × (ι → ℝ)) : f x = p x.1 + q x.2 := by
    change f x = f (x.1,0) + f (0,x.2)
    rw [←map_add]
    simp
  have f0 (x : (ι → ℝ) × (ι → ℝ)) :
      Complex.exp (↑(f x) * Complex.I) = phase (p x.1) * phase (q x.2) := by
    rw [pp,phase,phase,←Complex.exp_add,Complex.ofReal_add]
    congr 1
    ring
  have f1 (x : (ι → ℝ) × (ι → ℝ)) :
      Complex.exp (↑(f (mix x)) * Complex.I) = phase (u x.1) * phase (v x.2) := by
    rw [pp,phase,phase,←Complex.exp_add]
    simp only [mix,u,v,c,map_add,map_sub,map_smul,LinearMap.add_apply,
       LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    push_cast
    congr 1
    ring
  rw [charFunDual_apply,charFunDual_apply,integral_map mix_meas.aemeasurable (by fun_prop)]
  conv_lhs => simp only [f1]
  conv_rhs => simp only [f0]
  rw [integral_prod_mul (fun x => phase (u x)) (fun x => phase (v x)),
    integral_prod_mul (fun x => phase (p x)) (fun x => phase (q x)),
    h u,h v,h p,h q,←Complex.ofReal_mul,←Complex.ofReal_mul,←Real.exp_add,←Real.exp_add]
  congr 2
  have hc : c*c = 1/2 := Real.mul_self_sqrt (by norm_num)
  simp only [u,v,map_add,map_sub,map_smul,LinearMap.add_apply,
       LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  linear_combination (-(p (A p)) - q (A q)) * hc

lemma gaussian_replica (h : Order.Centred μ A) : Replica μ := by
  intro F hf hi hk
  have mp := gaussian_mix h
  have he : (∫ x, F x ∂μ.prod μ) = ∫ x, (F ∘ mix) x ∂μ.prod μ := by
    exact (congrArg (fun ν => ∫ x, F x ∂ν) mp.map_eq.symm).trans
      (integral_map mix_meas.aemeasurable hf.aestronglyMeasurable)
  have hp : KernelPSD (fun (x y : ι → ℝ) => F (mix (x,y))) := by
    intro n x c
    simpa only [zero_add,mix] using hk 0 n (fun i => Real.sqrt (1/2) • x i) c
  rw [he]
  exact hp.integral μ (hf.comp mix_meas) ((mp.integrable_comp hf.aestronglyMeasurable).mpr hi)

variable {n : ℕ}

def meanFree (f : Heights n → ℝ) (x : Heights n) :=
   ∫ t, f (readFree (x,t)) ∂angleLaw

def periodic (f : Heights n → ℝ) : Prop :=
    ∀ x, Function.Periodic (fun t => f (readFree (x,t))) (2*Real.pi)

lemma read_cont : Continuous (readFree (n:=n)) := by unfold readFree centered averageH; fun_prop

lemma meanFree_cont {f : Heights n → ℝ} (hf : Continuous f) :
    Continuous (meanFree f) := by
  unfold meanFree angleLaw
  simp_rw [integral_smul_measure, ←integral_Icc_eq_integral_Ioc]
  have ha := continuous_parametric_integral_of_continuous
    (μ:=volume) (f:=fun x t => f (readFree (x,t))) (hf.comp read_cont)
    (isCompact_Icc (a:=0) (b:=2*Real.pi))
  exact ha.const_smul ((ENNReal.ofReal (2*Real.pi))⁻¹.toReal)

variable {p : Site n} {d : ℝ}

lemma meanFree_int {f : Heights n → ℝ} (hd : 0 < d) (hf : Continuous f)
    (hi : Integrable f (quotientBare p d)) :
    Integrable (meanFree f) (anchor p d).law ∧
    (∫ x, f x ∂quotientBare p d) = ∫ x, meanFree f x ∂(anchor p d).law := by
  have := (anchor p d).prob (anchored p d hd)
  have hh := hi.comp_measurable read_cont.measurable
  refine ⟨hh.integral_prod_left,?_⟩
  rw [quotientBare,integral_map read_cont.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ hh

lemma anchor_rep (p : Site n) (hd : 0 < d) : Replica (anchor p d).law := by
  have := (anchor p d).prob (anchored p d hd)
  have h : Order.Centred (anchor p d).law (Order.inv _ (anchored p d hd)) :=
    Order.inv_law (anchored p d hd)
  exact gaussian_replica h

lemma free_cross {f g h k : Heights n → ℝ} (hd : 0 < d)
    (ff : Continuous f) (fg : Continuous g) (fh : Continuous h) (fk : Continuous k)
    (pf : periodic f) (pg : periodic g) (ph : periodic h) (pk : periodic k)
    (If : Integrable f (quotientBare p d)) (Ig : Integrable g (quotientBare p d))
    (Ih : Integrable h (quotientBare p d)) (Ik : Integrable k (quotientBare p d))
    (psd : ∀ c, KernelPSD (fun u v => f (c+u+v)*h (u-v)-g (c+u+v)*k (u-v))) :
    (∫ x, g x ∂quotientBare p d) * (∫ x, k x ∂quotientBare p d) ≤
      (∫ x, f x ∂quotientBare p d) * (∫ x, h x ∂quotientBare p d) := by
  have := (anchor p d).prob (anchored p d hd)
  obtain ⟨af,bf⟩ := meanFree_int hd ff If
  obtain ⟨ag,bg⟩ := meanFree_int hd fg Ig
  obtain ⟨ah,bh⟩ := meanFree_int hd fh Ih
  obtain ⟨ak,bk⟩ := meanFree_int hd fk Ik
  rw [bg,bk,bf,bh]
  refine (anchor_rep p hd).cross (meanFree_cont ff).measurable (meanFree_cont fg).measurable
    (meanFree_cont fh).measurable (meanFree_cont fk).measurable af ag ah ak ?_
  intro c
  let K (u v : Heights n × ℝ) :=
    f (readFree (c+u.1+v.1,u.2+v.2))*h (readFree (u.1-v.1,u.2-v.2)) -
    g (readFree (c+u.1+v.1,u.2+v.2))*k (readFree (u.1-v.1,u.2-v.2))
  have Kc : Continuous (Function.uncurry K) := by
    have hr := read_cont (n:=n)
    unfold Function.uncurry K
    fun_prop
  have H : KernelPSD K := by
    have e (u v : Heights n × ℝ) : readFree (c+u.1+v.1,u.2+v.2) =
        centered c + readFree u + readFree v := by
      ext i; simp [readFree,centered,averageH,sum_add_distrib]; ring
    have q (u v : Heights n × ℝ) : readFree (u.1-v.1,u.2-v.2) =
        readFree u - readFree v := by
      ext i; simp [readFree,centered,averageH,sum_sub_distrib]; ring
    intro m u b
    simp only [K,e,q]
    exact psd (centered c) m (readFree ∘ u) b
  convert kernel_fold K (fun u v => Kc.comp (show Continuous
    (fun z : ℝ × ℝ => ((u,z.1),(v,z.2))) by fun_prop)) H using 1
  funext u v
  have hr := read_cont (n:=n)
  unfold meanFree K
  rw [angleFold (by fun_prop) (by fun_prop) (pf _) (ph _),
      angleFold (by fun_prop) (by fun_prop) (pg _) (pk _),
      integral_sub (anglePair_int (by fun_prop)) (anglePair_int (by fun_prop))]

end Debye.Grid

