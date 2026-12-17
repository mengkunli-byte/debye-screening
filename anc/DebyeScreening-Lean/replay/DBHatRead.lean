import DBHatBlend
import DBCellCover
/-! # Linear functionals on a smooth interpolation agree up to the modulus of continuity -/
open MeasureTheory Finset Set Filter Topology
noncomputable section
namespace Debye.Hat
open Grid Energy

def pitch (q : Square) (b : Wall) (N : ℕ) := 2*q.radius/((order q N:ℝ)+extra b)

variable {b : Wall} {q : Square} {L : ℝ}

lemma order_pos (q : Square) (N : ℕ) : 0 < order q N := Nat.succ_pos _

lemma pitch_pos (q : Square) (b : Wall) (N : ℕ) : 0 < pitch q b N := by
  have h := order_pos q N
  have he : 0 ≤ extra b := by unfold extra; split <;> norm_num
  unfold pitch
  exact div_pos (mul_pos two_pos q.pos) (by positivity)

lemma pitch_width (q : Square) (b : Wall) (N : ℕ) :
    ((order q N:ℝ)+extra b) * pitch q b N = 2*q.radius := by
  have h := order_pos q N
  have he : 0 ≤ extra b := by unfold extra; split <;> norm_num
  exact mul_div_cancel₀ _ (show (order q N:ℝ)+extra b ≠ 0 by positivity)

lemma geom (q : Square) {N : ℕ} (hN : 0 < N) :
    |(order q N:ℝ)*mesh N - 2*q.radius| ≤ mesh N := by
  have hp : (0:ℝ) < N := by positivity
  have hz := q.pos
  rw [abs_le,order,mesh,← div_eq_mul_inv]
  push_cast
  constructor <;> field_simp <;> try rw [mul_comm (N:ℝ) q.radius]
  all_goals linarith [Nat.floor_le (show 0 ≤ q.radius*(N:ℝ) by positivity),
    Nat.lt_floor_add_one (q.radius*N)]

lemma pitch_ratio (q : Square) (b : Wall) :
    Tendsto (fun N => pitch q b N / mesh N) atTop (𝓝 1) := by
  have h : Tendsto (fun N => (order q N:ℝ)*mesh N) atTop (𝓝 (2*q.radius)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_gt_atTop 0,mesh_zero.eventually (gt_mem_nhds hε)] with N hN hn
    rw [Real.dist_eq]
    exact (geom q hN).trans_lt hn
  have h' : Tendsto (fun N => ((order q N:ℝ)+extra b)*mesh N) atTop (𝓝 (2*q.radius)) := by
    simpa only [add_mul,mul_zero,add_zero] using h.add (mesh_zero.const_mul (extra b))
  have hdiv := (tendsto_const_nhds (x:=2*q.radius)).div h' (mul_pos two_pos q.pos).ne'
  rw [div_self (mul_pos two_pos q.pos).ne'] at hdiv
  apply hdiv.congr
  intro N
  exact div_mul_eq_div_div _ _ _

lemma pitch_zero (q : Square) (b : Wall) : Tendsto (pitch q b) atTop (𝓝 0) := by
  have h := (pitch_ratio q b).mul mesh_zero
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact div_mul_cancel₀ _ (show mesh N ≠ 0 by unfold mesh; positivity)

def table (R : Ramp L) (q : Square) (b : Wall) (N : ℕ) :
    Frame q (order q N) b L (pitch q b N) :=
  let X (o : ℝ) := Line.make (A:=o-q.radius) (B:=o+q.radius) R (pitch_pos q b N)
    (by linarith [q.pos]) (by linarith [pitch_width q b N]) (order_pos q N)
  ⟨X q.center.1, X q.center.2,rfl,rfl,rfl,rfl⟩

lemma axis_near {N : ℕ} (hN : 0 < N) (S : Line (order q N) b L (pitch q b N))
    {o : ℝ} (hs : S.A = o-q.radius) {x : ℝ} {i : Fin (order q N)} (hx : S.hat i x ≠ 0) :
    |x - (o + ((i.val:ℝ)+1/2-(order q N:ℝ)/2)*mesh N)| ≤
    3*pitch q b N+2*mesh N := by
  have hc := S.close hx
  rw [hs,abs_le] at hc
  have hu : (i.val:ℝ) ≤ order q N := by exact_mod_cast i.isLt.le
  have hd : |(i.val:ℝ) * (pitch q b N - mesh N)| ≤ pitch q b N + mesh N := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    refine le_trans (mul_le_mul_of_nonneg_right hu (abs_nonneg _)) ?_
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (order q N)),← abs_mul,abs_le]
    have hh := pitch_width q b N
    have he := abs_le.mp (geom q hN)
    have hp := pitch_pos q b N
    unfold extra at hh
    split at hh <;> constructor <;> linarith [he.1,he.2]
  have h := abs_le.mp (geom q hN)
  have ha : 0 < mesh N := by unfold mesh; positivity
  rw [abs_le] at hd ⊢
  constructor <;> linarith [hc.1,hc.2,h.1,h.2,hd.1,hd.2]

lemma nearby {N : ℕ} (hN : 0 < N) (G : Frame q (order q N) b L (pitch q b N))
    {z : Plane} {i : Site (order q N)} (hz : G.piece i z ≠ 0) :
    dist z (location q.center (mesh N) i) ≤ 3*pitch q b N+2*mesh N := by
  rw [dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (axis_near hN G.S G.hSA (left_ne_zero_of_mul hz))
    (axis_near hN G.T G.hTA (right_ne_zero_of_mul hz))

lemma price_error (q : Square) (b : Wall) (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, (ε/2)*(pitch q b N)^2 + C*|(pitch q b N)^2 - (mesh N)^2| ≤
      ε * (mesh N)^2 := by
  have h := (pitch_ratio q b).pow 2
  have h' := (h.const_mul (ε/2)).add (((h.sub_const 1).abs).const_mul C)
  simp only [one_pow,sub_self,abs_zero,mul_zero,mul_one,add_zero] at h'
  filter_upwards [eventually_gt_atTop 0,h'.eventually (ge_mem_nhds
    (show ε/2 < ε by linarith))] with N hN hprice
  have ha : 0 < (mesh N)^2 := by unfold mesh; positivity
  rw [div_pow,← div_self ha.ne' (a:=mesh N ^ 2),← sub_div,abs_div,abs_of_pos ha] at hprice
  rw [← div_le_iff₀ ha,add_div, mul_div_assoc,mul_div_assoc]
  exact hprice

def bill {n : ℕ} {l : ℝ} (G : Frame q n b L l) (f : Test) (i : Site n) :=
  ∫ z in q.inside, f.1 z * G.piece i z

lemma bill_price (q : Square) (b : Wall) (f : Test) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ G : Frame q (order q N) b L (pitch q b N),
      ∀ i, |testArray q N f i - bill G f i| ≤ ε * (mesh N)^2 := by
  obtain ⟨C,hC⟩ := f.2.2.exists_bound_of_continuous f.2.1.continuous
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (f.2.2.uniformContinuous_of_continuous f.2.1.continuous) (ε/2) (half_pos hε)
  have h := ((pitch_zero q b).const_mul 3).add (mesh_zero.const_mul 2)
  simp only [mul_zero,add_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hδ),price_error q b C ε hε,
    eventually_gt_atTop 0] with N hN hc ha G i
  let x := location q.center (mesh N) i
  have h₁ : |bill G f i - (pitch q b N)^2*f.1 x| ≤ ε/2*(pitch q b N)^2 := by
    have g : IntegrableOn (G.piece i) q.inside := Frame.inside_int (G.cont_piece i).continuous
    have hi : IntegrableOn (fun z => f.1 z * G.piece i z) q.inside := Frame.inside_int (q:=q) (f.2.1.continuous.mul (G.cont_piece i).continuous)
    unfold bill
    rw [← G.mass i,← integral_mul_const,← integral_sub hi (g.integrable.mul_const _),
      ← integral_const_mul,← Real.norm_eq_abs]
    refine le_trans (norm_integral_le_integral_norm _) (integral_mono
      (hi.integrable.sub (g.integrable.mul_const (f.1 x))).norm (g.integrable.const_mul _) ?_)
    intro z
    change ‖f.1 z * G.piece i z - G.piece i z * f.1 x‖ ≤ _
    rw [Real.norm_eq_abs,mul_comm (G.piece i z),← sub_mul,abs_mul,
      abs_of_nonneg (G.piece_nonneg _ _)]
    by_cases hz : G.piece i z = 0
    · simp [hz]
    · have hm := hu (show dist z x < δ from (nearby ha G hz).trans_lt hN)
      rw [Real.dist_eq] at hm
      exact mul_le_mul_of_nonneg_right hm.le (G.piece_nonneg _ _)
  rw [abs_sub_comm]
  change |bill G f i - (mesh N)^2*f.1 x| ≤ _
  refine le_trans (abs_sub_le _ ((pitch q b N)^2*f.1 x) _) (le_trans (add_le_add h₁ ?_) hc)
  rw [← sub_mul,abs_mul,mul_comm C]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hC x) (abs_nonneg _)

lemma probe_read {n : ℕ} [NeZero n] {l : ℝ} (G : Frame q n b L l) (f : Test) (u : Heights n) :
    (Probe.test f).read q (centerProbe b q (G.trial (centerAt b u))) =
      ∑ i, bill G f i * centerAt b u i := by
  have hi i : IntegrableOn (fun z => f.1 z * G.piece i z) q.inside := Frame.inside_int (q:=q) (f.2.1.continuous.mul (G.cont_piece i).continuous)
  rw [G.centered_int]
  simp only [Probe.read,Frame.value,bill,mul_sum,← mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (hi i).integrable.mul_const (centerAt b u i))]
  simp only [integral_mul_const]

end Debye.Hat
