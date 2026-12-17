import DBCloudShift
open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ComplexConjugate Classical
noncomputable section
namespace Debye.Recovery.Cloud
variable {m M J k h T : ℕ} {U V : Plane} {α e : ℝ}
  {X : Type} [MeasurableSpace X] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [BorelSpace X] {μ : Measure X} [IsGaussian μ] {F : Plane → StrongDual ℝ X}

/-! Tiling and sparse observation sites. We need only one point cloud
with enough dyadic divisibility; the estimates are uniform in the field. -/

def av (k : ℕ) (f : Square k → ℝ) : ℝ := ∑ i, uniformSquare k i * f i

@[simp] lemma av_const (hk : 0<k) (r : ℝ) : av k (fun _ => r) = r := by
  rw [av, ← sum_mul, (uniform_weights hk).norm, one_mul]

lemma av_le {f g : Square k → ℝ} (h : ∀ i,f i ≤ g i) : av k f ≤ av k g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (by unfold uniformSquare; positivity)

lemma av_bound {f : Square k → ℝ} (hk : 0<k) {c : ℝ} (h : ∀ i,f i ≤ c) : av k f ≤ c :=
  (av_le (g:=fun _=>c) h).trans_eq (av_const hk c)

lemma av_add (f g : Square k → ℝ) :
    av k (fun i => f i+g i) = av k f + av k g := by
  simp only [av,mul_add,sum_add_distrib]

lemma av_sub (f g : Square k → ℝ) :
    av k (fun i => f i-g i) = av k f - av k g := by
  simp only [av,mul_sub,sum_sub_distrib]

lemma av_mul (c : ℝ) (f : Square k → ℝ) :
    av k (fun i => c*f i) = c*av k f := by
  simp only [av,mul_sum,mul_left_comm c]

def place (k : ℕ) (U : Plane) (a : Square k) : Plane := grid 1 k a + U

lemma site_cloud (hkm : k ≤ m) (hU : Aligned m J U) (a : Square k) :
    place k U a ∈ cloud m := by
  apply mem_cloud
  intro r
  obtain ⟨i,hi,hi'⟩ := grid_at a r
  obtain ⟨u,hu,hu'⟩ := hU r
  have hh : 2^J*u ≤ m := by
    rw [hu] at hu'
    rw [← Nat.cast_le (α:=ℝ)]
    push_cast
    exact hu'
  refine ⟨i+2^J*u,?_,by omega⟩
  simp only [place,PiLp.add_apply, hi, hu, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]

lemma grid_norm (a : Square k) : ‖grid 1 k a‖ ≤ 2*(k:ℝ) := by
  apply aligned_norm (J:=0)
  intro r
  obtain ⟨i,hi,hi'⟩ := grid_at a r
  exact ⟨i,by simpa using hi,by rw [hi];exact Nat.cast_le.mpr hi'.le⟩

lemma same_bound (a b : Square k) :
    ‖place k U a - place k U b‖ ≤ 4*(k:ℝ) := by
  rw [place,place,add_sub_add_right_eq_sub]
  exact (norm_sub_le _ _).trans (by linarith [grid_norm a,grid_norm b])

lemma spaced (ht : 0<T) (hk : 0<k) {a b : Square h} (hab : a ≠ b) :
    (T:ℝ)*k ≤ ‖grid ((T:ℝ)*k) h a - grid ((T:ℝ)*k) h b‖ := by
  have ha := grid_regular ((T:ℝ)*k) h a b
  have hb := grid_regular ((T:ℝ)*k) h b a
  rw [norm_sub_rev] at hb
  have H (i j : Fin h) (hij : i.val<j.val) :
      (T:ℝ)*k ≤ (T:ℝ)*k*((j.val:ℝ)-i.val) := by
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast hij
  rcases lt_trichotomy a.1.val b.1.val with e|e|e
  · exact (H _ _ e).trans hb.1
  · rcases lt_trichotomy a.2.val b.2.val with f|f|f
    · exact (H _ _ f).trans hb.2
    · exact (hab (Prod.ext (Fin.ext e) (Fin.ext f))).elim
    exact (H _ _ f).trans ha.2
  exact (H _ _ e).trans ha.1

lemma coarse (hJ : k=2^J) (a : Square M) :
    Aligned (M*k) J (grid k M a) := by
  subst k
  intro r
  fin_cases r
  · refine ⟨a.1.val,by simp [grid],?_⟩
    simp [grid, mul_comm]
  · refine ⟨a.2.val,by simp [grid],?_⟩
    simp [grid, mul_comm]

lemma sparse (hJ : k=2^J) (T : ℕ) (a : Square h) :
    Aligned (T*h*k) J (grid ((T:ℝ)*k) h a) := by
  subst k
  intro r
  have h₀ (x : Fin h) : (T:ℝ)*2^J*x.val ≤ ((T*h*(2^J:ℕ):ℕ):ℝ) := by
    push_cast
    rw [mul_right_comm]
    gcongr
    exact x.isLt.le
  fin_cases r
  · refine ⟨T*a.1.val,by simp [grid]; ring,?_⟩
    simpa [grid] using h₀ a.1
  · refine ⟨T*a.2.val,by simp [grid]; ring,?_⟩
    simpa [grid] using h₀ a.2

def tileEquiv (M k : ℕ) : Square M × Square k ≃ Square (M*k) :=
  (Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)

lemma tile_at (i : Square M) (a : Square k) :
    grid 1 _ (tileEquiv M k (i,a)) = place k (grid k M i) a := by
  ext r
  fin_cases r <;> simp [place,grid,tileEquiv,finProdFinEquiv,Equiv.prodProdProdComm]

omit [MeasurableSpace X] [BorelSpace X] in
lemma whole (F : Plane → StrongDual ℝ X) (f : X) :
    av M (fun i => shiftedMean F k (grid k M i) f) = cloudMean F (M*k) f := by
  unfold cloudMean
  rw [← (tileEquiv M k).sum_comp, Fintype.sum_prod_type]
  simp only [av,uniformSquare,tile_at,place,shiftedMean,div_eq_mul_inv,
    ← sum_mul, ← mul_sum, Nat.cast_mul,mul_pow,mul_inv]
  ring
end Debye.Recovery.Cloud
