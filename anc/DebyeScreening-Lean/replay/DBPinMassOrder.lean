import DBPinOrders

/-! The positive-mass ledger. Kernels are restricted to the region
that meets the integral cuts, not dominated by a spatially homogeneous
charge over the full uncut box. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Grid.Trail
open Pins Cross Slits
variable {n N R : ℕ} {c : Site n} {d z bK K M Z t A : ℝ} {B : RealBox (Site n)}

def hotCeil (d bK M Z K : ℝ) :=
  max (729*K) (firstPrice (Slits.budget d bK M Z 6) (energyPrice d (81*K)))

def hotOrder (d bK M Z K : ℝ) :=
  billed (Slits.price d bK M Z (81*K + 81) 6) (hotCeil d bK M Z K)

lemma hot_nonneg (d bK M Z : ℝ) (hK : 0 ≤ K) :
    0 ≤ hotOrder d bK M Z K :=
  billed_nonneg _ ((by positivity : 0 ≤ 729*K).trans (le_max_left _ _))

lemma hot_trace (h : Upper B c N R K) (hK : 0≤K)
    (hg : B.Grounded) (ha : ∀ i,0 ≤ B.activity i) (H : Finset (Site n)) :
    Trace B H c N R (81*K) := by
  intro S hs hk
  have ht := ground_unpinned hg ha H (Pool.marker S)
  simp_rw [←wipe_sum,Pool.marker_read] at ht
  have hv : (S.card:ℝ) ≤ 81*(N:ℝ)^2 := by exact_mod_cast hk
  exact (ht.trans (h S hs)).trans ((mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ K*(N:ℝ)^2)).trans_eq (by ring))

theorem hot_order (cfg : Config N d bK M Z t A)
    (h : Upper B c N R K) (hK : 0≤K) (hg : B.Grounded) (ha : ∀ i,0≤B.activity i)
    (hR : 10000≤R) (hs : SitesSafe c N R)
    (hf : Focus B (box n d A t .N) (region c (13*R*N)))
    {Ok : Finset (Site n) → Finset (Site n) → Prop}
    (ho : ∀ j k,Ok (traceAt c N R 8 j) (traceAt c N R 11 k)) :
    Nonempty (Invoice (Vessel.massive B hg ha) Ok (hotOrder d bK M Z K)) := by
  obtain ⟨⟨X⟩,⟨Y⟩⟩ := build hs cfg.unit hR
  let P := Vessel.massive B hg ha
  let F := hotCeil d bK M Z K
  have hF : 0≤F := (by positivity : 0 ≤ 729*K).trans (le_max_left _ _)
  have hD := price_nn cfg.small cfg.strength bK M (81*K + 81) 6
  have hm := room_of_safe hs
  let D := masked B hg (region c (13*R*N)) N
  refine send X Y hs ho hD hF (pack X Y hD (fun _ => D) ?_ ?_ ?_)
  · intro i _ j _
    refine Av.point fun _ => (h.cap hK cfg.unit (by omega) hg).trans
      (le_trans ?_ (total_inc (R:=R) (K:=729*K) (F:=F) (le_max_left _ _)))
    unfold Pins.total
    apply mul_le_mul_of_nonneg_left (le_add_of_nonneg_right _) (by positivity)
    positivity
  · intro w v
    exact (X.start_mass Y w v cfg hm hg ha hf (hot_trace h hK hg ha _)).trans (le_max_right _ _)
  intro i hi j hj ht w v
  let H := X.old Y i j (w,v)
  have hχ := hot_trace h hK hg ha H
  have hpay := X.insert Y w v P cfg hm hf hi hj ht (rfl : H=_) hχ hg
    (fun _ hi _ hj => ground_site_free hg H hi hj)
  have hx (p : Site n) (hp : p∉region c (13*R*N)) :
      (X.plan hD).patch i w p = 0 :=
    X.g.patch_out X.q cfg.unit hR hD (Nat.zero_le _) (Nat.mul_le_mul_right N
      (Nat.mul_le_mul_right R (by norm_num : 8≤11))) p
      (lt_of_not_ge (fun hs => hp (in_region.mpr hs))) i w
  have hy (p : Site n) (hp : p∉region c (13*R*N)) :
      (Y.plan hD).patch j v p = 0 :=
    Y.g.patch_out Y.q cfg.unit hR hD le_rfl le_rfl p
      (lt_of_not_ge (fun hs => hp (in_region.mpr hs))) j v
  exact hpay.trans_eq (masked_tally (N:=N) hg _ _ hx hy).symm

end Debye.Grid.Trail
