import DBRatioTestScore
open MeasureTheory Filter Finset
noncomputable section
namespace Debye

lemma component_le {Ω : Type} (i : Bool) (F : Ω → ℂ) (x : Ω) :
    |component i F x| ≤ ‖F x‖ := by
  cases i
  · exact Complex.abs_im_le_norm _
  · exact Complex.abs_re_le_norm _

lemma component_meas {Ω : Type} [MeasurableSpace Ω] {F : Ω → ℂ} (h : Measurable F)
    (i : Bool) : Measurable (component i F) := by
  cases i
  · exact Complex.measurable_im.comp h
  · exact Complex.measurable_re.comp h

namespace Grid
open Onsager
variable {k j l : ℕ} {d q bK z : ℝ} {Q R : Square} {s : Fin j}
    {P : SquareBlock (order Q j) k} {w : Weight}

lemma component_local (hj : 1 ≤ j) {F : Sample → ℂ} (hf : Reads R F) (i : Bool) :
    Local Q R j (component i F ∘ view d bK Q j) := by
  intro x y hxy
  have he : F (view d bK Q j x) = F (view d bK Q j y) :=
    hf.1 _ _ fun _ hw => local_weight hj hw hxy
  cases i <;> simp only [component,Function.comp_apply,he,↓reduceIte,Bool.false_eq_true]

def innerLeg (Q : Square) {j k : ℕ} (P : SquareBlock (order Q j) k)
    (d bK : ℝ) (w : Weight) (i : Site k) :=
  leg Q.center (mesh j) d bK true w (P.put i)

def shiftedLeg (Q : Square) {j k : ℕ} (P : SquareBlock (order Q j) k)
    (d bK : ℝ) (w : Weight) (x : Heights (order Q j)) (i : Site k) :=
  innerLeg Q P d bK w i * phase (P.projection (P.lift d x) i)

lemma leg_zero (hj : 1 ≤ j) (hw : w.localTo R) (i : Site (order Q j))
    (hi : ¬ distCell Q R j i ≤ R.radius+1) :
    leg Q.center (mesh j) d bK true w i = 0 := by
  have ha : mesh j ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hj)
  have hh : (∫ v in cell Q.center (mesh j) i, w v) =
      ∫ _v in cell Q.center (mesh j) i, (0:ℂ) := by
    refine setIntegral_congr_fun (measurable_cell _ _ _) fun v hv => hw v ?_
    intro hv'
    apply hi
    have hl : ‖location Q.center (mesh j) i - v‖ ≤ 1 := by
      have h1 := hv.1
      have h2 := hv.2
      rw [Set.mem_Ico] at h1 h2
      change max |(location Q.center (mesh j) i).1-v.1| |(location Q.center (mesh j) i).2-v.2| ≤ 1
      exact max_le (abs_le.mpr (by constructor <;> linarith only [ha,h1.1,h1.2]))
        (abs_le.mpr (by constructor <;> linarith only [ha,h2.1,h2.2]))
    have hn : ‖v-R.center‖ ≤ R.radius := hv'
    unfold distCell
    rw [← sub_add_sub_cancel _ v R.center]
    exact (norm_add_le _ _).trans ((add_le_add hl hn).trans_eq (add_comm _ _))
  simp [leg,hh,signed]

namespace Panel
variable (h : Panel Q R s P)
include h

theorem wave_eq (hw : w.localTo R) (x : Heights (order Q j)) (u : Heights k) :
    (view d bK Q j (P.fill d x u)).2 w = wave (shiftedLeg Q P d bK w x) u := by
  have h0 (i : Site (order Q j)) (hi : i ∉ P.points) :
      leg Q.center (mesh j) d bK true w i * phase (charge true * P.fill d x u i) = 0 := by
    rw [leg_zero s.pos hw i (fun hi' => hi (h.inside (by linarith only [h.deep hi']))),zero_mul]
  change signed (mark Q.center (mesh j) d bK (P.fill d x u) w) true = _
  rw [mark_split,←sum_subset (subset_univ P.points) (f:=fun i =>
    leg Q.center (mesh j) d bK true w i * phase (charge true * P.fill d x u i))
      (fun i _ hi => h0 i hi),SquareBlock.points,sum_map]
  simp only [wave,shiftedLeg,innerLeg,SquareBlock.projected,charge,↓reduceIte,one_mul,
    phase_add,mul_assoc]

theorem shifted_bound (hw : w.unitBound) (x : Heights (order Q j)) (i : Site k) :
    ‖shiftedLeg Q P d bK w x i‖ ≤ amplitude d bK (mesh j) * (1*(mesh j)^2) := by
  rw [shiftedLeg,norm_mul,phase_norm,mul_one,innerLeg]
  exact leg_le (by have := h.scale;unfold mesh;positivity) true (show ∀ y,‖w y‖≤1 from hw) _

theorem product_eq (u : Fin l → Bool) (ws : Fin l → Weight)
    (hw : ∀ i,(ws i).localTo R) (x : Heights (order Q j)) (v : Heights k) :
    ‖vertexProd u ws (view d bK Q j (P.fill d x v))‖ =
      ∏ i,‖wave (shiftedLeg Q P d bK (ws i) x) v‖ := by
  rw [vertexProd,norm_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [h.wave_eq (hw i)]
  cases u i <;> simp [signed]

end Panel
end Grid
end Debye
