import DBRatioBridge

/-! Locality and integrability of the actual cell observables.
The single-window assumptions below contain no covariance estimate. -/
open MeasureTheory Filter Finset
open scoped Classical
noncomputable section
namespace Debye.Grid

variable {Q q r : Square} {j : ℕ} {d z bK c C D L K M N : ℝ}

lemma local_test {F : Sample → ℝ} (hF : Cylinder (boxLocal q) F) :
    Local Q q j (F ∘ view d bK Q j) := by
  obtain ⟨S,_,k,p,_,rfl⟩ := hF
  intro x y hxy
  apply congrArg p
  funext s
  change _ * _ = _ * _
  apply congrArg (_ * ·)
  refine sum_congr rfl fun i _ => ?_
  by_cases h : distCell Q q j i ≤ q.radius
  · rw [hxy i (h.trans (by linarith))]
  rw [(k s).2 _ h,mul_zero,mul_zero]

lemma local_weight (hj : 1 ≤ j) {w : Weight} (hw : w.localTo q)
    {x y : Heights (order Q j)}
    (hxy : ∀ i,distCell Q q j i ≤ q.radius+1 → x i = y i) :
    mark Q.center (mesh j) d bK x w = mark Q.center (mesh j) d bK y w := by
  refine sum_congr rfl fun i _ => ?_
  by_cases h : distCell Q q j i ≤ q.radius+1
  · rw [hxy i h]
  have ha : mesh j ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hj)
  have hh : (∫ v in cell Q.center (mesh j) i, w v) = 0 := by
    have he : (∫ v in cell Q.center (mesh j) i, w v) =
        ∫ _v in cell Q.center (mesh j) i, (0:ℂ) := by
      refine setIntegral_congr_fun (measurable_cell _ _ _) fun v hv => hw v ?_
      intro hv'
      apply h
      have hl : ‖location Q.center (mesh j) i - v‖ ≤ 1 := by
        have h1 := hv.1
        have h2 := hv.2
        rw [Set.mem_Ico] at h1 h2
        change max |(location Q.center (mesh j) i).1-v.1| |(location Q.center (mesh j) i).2-v.2| ≤ 1
        exact max_le (abs_le.mpr (by constructor <;> linarith only [ha,h1.1,h1.2]))
          (abs_le.mpr (by constructor <;> linarith only [ha,h2.1,h2.2]))
      have hn : ‖v-q.center‖ ≤ q.radius := hv'
      unfold distCell
      rw [← sub_add_sub_cancel _ v q.center]
      exact (norm_add_le _ _).trans ((add_le_add hl hn).trans_eq (add_comm _ _))
    simpa using he
  rw [hh,zero_mul,zero_mul]

def Native (d z bK L M : ℝ) (q : Square) (F : Sample → ℝ) : Prop :=
  ∀ᶠ Q in Square.exhaust, ∀ᶠ j in atTop, ShellScore Q q j d z bK L M (F ∘ view d bK Q j)

theorem Native.slot {F : Sample → ℝ} (h : Native d z bK L M q F)
    (hd : 0 < d) (hF : Cylinder (boxLocal q) F) (hb : ∀ x, |F x| ≤ M) :
    Slot d z bK L M q F := by
  filter_upwards [h] with Q hQ
  filter_upwards [hQ] with j hj
  have := (stage d z bK Q j).prob (grounded _ d _ _ .D hd le_rfl (Or.inl rfl))
  refine ⟨?_,local_test hF,hj⟩
  have hm := hF.measurable (fun i => measurable_eval (i:Test))
  exact MemLp.of_bound (hm.comp (sample_measurable _ _ _ _)).aestronglyMeasurable M
    (ae_of_all _ (fun x => by simpa using hb (view d bK Q j x)))

def SignedNative (d z bK L M : ℝ) (q : Square) (F : Sample → ℂ) : Prop :=
  ∀ i : Bool, Native d z bK L M q (component i F)

def Reads (q : Square) (F : Sample → ℂ) : Prop :=
  (∀ a b : Sample, (∀ w : Weight, w.localTo q → a.2 w = b.2 w) → F a = F b) ∧
  Measurable F ∧
  ∀ (Q : Square) (j : ℕ), 1 ≤ j → ∀ d bK : ℝ,
    ∃ m : ℝ, ∀ x : Heights (order Q j), ‖F (view d bK Q j x)‖ ≤ m

theorem Reads.vertex {w : Weight} (hw : w.localTo q) (s : Bool) :
    Reads q (Vertex w s) := by
  refine ⟨(fun a b h => congrArg (fun z => signed z s) (h w hw)),measurable_vertex w s,?_⟩
  intro Q j hj d bK
  obtain ⟨B,hB⟩ := w.bdd
  have ht : 0 < mesh j := by unfold mesh; have : 0 < j := hj; positivity
  refine ⟨(mesh j)^2 * amplitude d bK (mesh j) * ((order Q j:ℝ)^2 * B),fun x => ?_⟩
  have he := mark_le Q.center ht d bK x hB
  cases s <;> simpa [Vertex,signed,view,sample] using he

theorem Reads.marks {k : ℕ} {w : Fin k → Weight} (hw : ∀ l, (w l).localTo q)
    (s : Fin k → Bool) : Reads q (vertexProd s w) := by
  refine ⟨?_,measurable_vertexProd s w,?_⟩
  · intro a b h
    exact prod_congr rfl fun l _ => congrArg (fun z => signed z (s l)) (h _ (hw l))
  intro Q j hj d bK
  choose m hm using fun l => (Reads.vertex (hw l) (s l)).2.2 Q j hj d bK
  refine ⟨∏ l, m l,fun x => ?_⟩
  rw [vertexProd,norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => hm l x)

theorem SignedNative.slot {F : Sample → ℂ} (h : SignedNative d z bK L M q F)
    (hd : 0 < d) (hF : Reads q F) (i : Bool) :
    Slot d z bK L M q (component i F) := by
  filter_upwards [h i] with Q hQ
  filter_upwards [hQ,eventually_ge_atTop 1] with j he hj
  have := (stage d z bK Q j).prob (grounded _ d _ _ .D hd le_rfl (Or.inl rfl))
  refine ⟨?_,?_,he⟩
  · obtain ⟨m,hm⟩ := hF.2.2 Q j hj d bK
    have hm' : Measurable ((component i F) ∘ view d bK Q j) := by
      apply Measurable.comp _ (sample_measurable _ _ _ _)
      cases i
      · exact Complex.measurable_im.comp hF.2.1
      exact Complex.measurable_re.comp hF.2.1
    refine MemLp.of_bound hm'.aestronglyMeasurable m (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    cases i
    · exact (Complex.abs_im_le_norm _).trans (hm x)
    exact (Complex.abs_re_le_norm _).trans (hm x)
  intro x y hxy
  have hxy' := hF.1 (view d bK Q j x) (view d bK Q j y) (fun _ hw => local_weight hj hw hxy)
  cases i <;> simp [component,hxy']

end Debye.Grid
