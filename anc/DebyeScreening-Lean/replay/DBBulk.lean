import DBRoomBond
import DBPatchDecay

/-!
# The last free-to-real step of the exponential bound

Only three local inputs on an actual free square occur: its susceptibility
on neutral coefficients, its principal mean, and the diameter test after
choosing that representative. Product comparison is independent of this
last choice. The free square does not depend on the ambient exhaustion.
-/
open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Debye.Cross
open Grid

def centerPin (R : ℕ) : Site (side R) :=
  (⟨24*R, by unfold side; omega⟩,⟨24*R, by unfold side; omega⟩)

def reference (β z bK : ℝ) (s N : ℕ) :=
  Grid.freeLaw (centerPin (s*N)) β (act β z bK (mesh N))

def localCost (β z bK : ℝ) (s N : ℕ) :=
  ∫ v, raw (box (side (s*N)) β (act β z bK (mesh N)) 0 .N)
      (inner (s*N)) (s*N) (0,0) (principalLift univ (Real.pi/4) v)
    ∂reference β z bK s N

def Macro (β z bK : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ s in (atTop : Filter ℕ),
    ∀ᶠ N in (atTop : Filter ℕ), localCost β z bK s N ≤ ε

def Room.copies {d R n : ℕ} (h : Room d R n) (μ : Measure (Heights (side R))) (x : Cell) :
    Measure (Heights d) :=
  if hx : x ∈ square n then μ.map (placed (h.index hx)) else 0

def PotCompare (β z bK K : ℝ) : Prop :=
  ∀ᶠ s in (atTop : Filter ℕ), ∀ᶠ Q in Square.exhaust, ∀ᶠ N in (atTop : Filter ℕ),
    ∀ h : Room (order Q N) (s*N) (depth s Q),
      CompareCore (stage β z bK Q N) (origin (s*N)) (s*N) (depth s Q) (Real.pi/4) K
        (h.copies (reference β z bK s N))

variable {β z bK K C L p ε : ℝ} {s N n : ℕ} {Q : Square}

lemma reference_prob (hd : 0 < β) (z bK : ℝ) (s N : ℕ) :
    IsProbabilityMeasure (reference β z bK s N) := Grid.freeLaw_prob _ hd _

lemma free_to_control (hd : 0 < β) (hK : 0 ≤ K)
    (hs : 0 < s) (hC : 0 ≤ C) (hχ : Grid.NeutralChi β z bK C)
    (hε : K*(ε+ε+ε) ≤ p^2500)
    (hsmall : 9*(C/(s:ℝ)^2)/(Real.pi/4/2)^2 ≤ ε)
    (ha : ∀ᶠ N in (atTop : Filter ℕ), ∀ u : Site (side (s*N)),
      (Grid.freeLaw u β (act β z bK (mesh N))).real
        {v | Real.pi/8 < |principal (Real.pi/4) (averageH v)|} ≤ ε)
    (hm : ∀ᶠ N in (atTop : Filter ℕ), localCost β z bK s N ≤ ε)
    (hc : ∀ᶠ Q in Square.exhaust, ∀ᶠ N in (atTop : Filter ℕ),
      ∀ h : Room (order Q N) (s*N) (depth s Q),
      CompareCore (stage β z bK Q N) (origin (s*N)) (s*N) (depth s Q) (Real.pi/4) K
        (h.copies (reference β z bK s N))) :
    MeshControl β z bK s (Real.pi/4) p := by
  filter_upwards [hc,fit_eventual hs] with q hq hf
  filter_upwards [hq,ha,hm,of_free_chi hd hC hχ,eventually_gt_atTop 0]
    with j hj ha' hm' hχ' hj'
  let r := hf.room_for hj'
  have := reference_prob hd z bK s j
  have hj₀ : j ≤ side (s*j) := by
    have := Nat.le_mul_of_pos_left j hs
    unfold side
    omega
  apply control (C:=C*(j:ℝ)^2) _ (grounded _ _ _ _ _ hd le_rfl (Or.inl rfl))
    (by positivity) (hf.tile hj') hK (hj r)
  intro x hx
  simp only [Room.copies,hx,↓reduceDIte]
  refine ⟨_,r.index_core hx,inferInstance,placed_neutral _ (hχ' _ hj₀ _),?_⟩
  rw [r.index_integral hx,placed_compass]
  have hu : C*(j:ℝ)^2/((s*j:ℕ):ℝ)^2 = C/(s:ℝ)^2 := by
    push_cast
    field_simp
  rw [hu]
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add hm' (ha' _)) hsmall) hK).trans hε


lemma rate_exists : ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ Rate p := by
  have he := Real.add_one_le_exp 1
  let a := 81*4*Real.exp 1
  have ha : 1 ≤ a := by unfold a; linarith
  have hp : 0 < a := by linarith
  refine ⟨(1/128)/a,by positivity, (div_le_one hp).mpr (by linarith),?_⟩
  change a*((1/128)/a) ≤ 1/128
  rw [mul_div_cancel₀ _ hp.ne']

theorem bulk_decay (hd : 0 < β) (hK : 0 < K) (hC : 0 ≤ C)
    (h₁ : GridChi β z bK L) (h₂ : Grid.NeutralChi β z bK C)
    (ha : Grid.AngleRisk β z bK) (hm : Macro β z bK) (hc : PotCompare β z bK K) :
    ∃ c : ℝ, 0 < c ∧ ConnectionDecay β z bK c := by
  obtain ⟨p,hp,hp',hr⟩ := rate_exists
  let ε := p^2500/(3*K)
  have hε : 0 < ε := by unfold ε; positivity
  have hg : K*(ε+ε+ε) ≤ p^2500 := by
    rw [show ε+ε+ε=3*ε by ring,←mul_assoc,mul_comm K]
    exact (mul_div_cancel₀ _ (by positivity : 3*K ≠ 0)).le
  have ht : Tendsto (fun i : ℕ => (i:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun i : ℕ => C/(i:ℝ)^2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have hv : Tendsto (fun i : ℕ => 9*(C/(i:ℝ)^2)/(Real.pi/4/2)^2) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div] using (hu.const_mul 9).div_const ((Real.pi/4/2)^2)
  have hw : Tendsto (fun i : ℕ => L/(i:ℝ)^2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have hf : ∀ᶠ s in (atTop : Filter ℕ),
      (∀ᶠ N in (atTop : Filter ℕ), localCost β z bK s N ≤ ε) →
      ∃ c : ℝ, 0 < c ∧ ConnectionDecay β z bK c := by
    filter_upwards [hc,ha ε hε,eventually_gt_atTop 0,hv.eventually (gt_mem_nhds hε),
      hw.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with s hcs has hs hvs hws hms
    have h := free_to_control hd hK.le hs hC h₂ hg hvs.le has hms hcs
    refine ⟨exponent s,exponent_pos hs,h.decay hd h₁ hs hws.le ?_ hp.le hp' hr⟩
    linarith [Real.two_le_pi]
  obtain ⟨_,hw',hf'⟩ := ((hm ε hε).and_eventually hf).exists
  exact hf' hw'

end Debye.Cross
