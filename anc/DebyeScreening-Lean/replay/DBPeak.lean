import DBSmoothUpper
import DBGreenTerms
/-! Translating the discrete variational optimum and controlling o(1)
errors in the energy dual norm. Both walls and the angle convention
are kept, without choosing any inverse for the singular Neumann form. -/
open MeasureTheory Finset Filter Topology
noncomputable section
namespace Debye.Grid
variable {q : Square} {n : ℕ} {d : ℝ} {b : Wall}

def price (b : Wall) (v : Heights n) : Module.Dual ℝ (Heights n) :=
  if b=.D then RealBox.source v else sourceN v

lemma price_read (b : Wall) (v u : Heights n) :
    price b v u = ∑ i, v i * centerAt b u i := by
  unfold price centerAt
  split
  · exact RealBox.source_apply _ _
  · exact sourceN_apply _ _

def Peak (b : Wall) (d : ℝ) (F : Module.Dual ℝ (Heights n)) (M : ℝ) : Prop :=
  IsLUB {z | ∃ u, z = 2*F u - (box n d 0 0 b).q u} M

lemma price_lub {v : Heights n} {M : ℝ} :
    Peak b d (price b v) M ↔ IsLUB (scores b d v) M := by
  simp only [Peak,scores,price_read]

lemma price_exists (hb : b ≠ .P) (hd : 0 < d) (v : Heights n) (hn : 0 < n) :
    ∃ M, IsLUB (scores b d v) M := by
  cases b with
  | D => exact ⟨_,scores_D hd v⟩
  | N => exact ⟨_,scores_N hd (⟨0,hn⟩,⟨0,hn⟩) v⟩
  | P => contradiction

lemma Peak.shift {F : Module.Dual ℝ (Heights n)} {M : ℝ}
    (h : Peak b d F M) (T : Heights n) :
    Peak b d (F - (box n d 0 0 b).action T)
      (M - (2 * F T - (box n d 0 0 b).q T)) := by
  let B := box n d 0 0 b
  have he (u : Heights n) :
      2 * (F-B.action T) u - B.q u = (2*F (u+T) - B.q (u+T)) - (2*F T - B.q T) := by
    rw [←B.polar_diag (u+T),← B.action_apply, map_add B.action,LinearMap.add_apply,
      map_add,map_add,map_add,LinearMap.sub_apply,B.action_apply,B.action_apply,
      B.action_apply u T,B.action_apply T T,B.polar_symm u T,B.polar_diag,B.polar_diag]
    ring
  constructor
  · rintro y ⟨u,rfl⟩
    rw [he u]
    exact sub_le_sub (h.1 ⟨u+T,rfl⟩) le_rfl
  · intro a ha
    refine sub_le_iff_le_add.mpr (h.2 ?_)
    rintro y ⟨u,rfl⟩
    have hu := ha (show 2*(F-B.action T) (u-T) - B.q (u-T) ∈
      {z | ∃ v, z=2*(F-B.action T) v-B.q v} from ⟨_,rfl⟩)
    rw [he,sub_add_cancel] at hu
    exact sub_le_iff_le_add.mp hu

lemma peak_cap (hd : 0 < d) {M a : ℝ} (h : M < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {n : ℕ} (F G : Module.Dual ℝ (Heights n)) (u v : ℝ),
      Peak b d F u → Peak b d G v → v ≤ M →
      (∀ y, |F y - G y| ≤ ε * (1+(box n d 0 0 b).q y)) → u ≤ a := by
  obtain ⟨t,L,ε,ht,hL,hε,h₁,h₂⟩ := loss_parameters h zero_lt_one
  refine ⟨ε,hε,?_⟩
  intro n F G u v hf hg hm he
  apply hf.2
  rintro z ⟨x,rfl⟩
  have hh := hg.1 (show 2*G (t • x) - (box n d 0 0 b).q (t • x) ∈
    {y | ∃ w, y = 2*G w - (box n d 0 0 b).q w} from ⟨_,rfl⟩)
  rw [map_smul,smul_eq_mul,RealBox.q_smul] at hh
  have hn := mesh_q_nonneg hd b x
  exact priced_score ht h₁ h₂ hn (by simpa only [one_mul] using he x)
    (le_trans (sub_le_sub_left (le_mul_of_one_le_left (mul_nonneg (sq_nonneg t) hn) hL.le) _)
      (hh.trans hm))

theorem peak_limit (hd : 0 < d) (hb : b ≠ .P) {f : Test} {M : ℝ} {v : ℕ → ℝ}
    {F : ∀ N, Module.Dual ℝ (Heights (order q N))}
    (hm : IsLUB (Radial.variational b q d
      (fun u => (Probe.test f).read q (centerProbe b q u))) M)
    (hv : ∀ N, Peak b d (F N) (v N))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ u,
      |F N u - price b (testArray q N f) u| ≤ ε*(1 + (box (order q N) d 0 0 b).q u)) :
    Tendsto v atTop (𝓝 M) := by
  choose s hs using fun N => price_exists hb hd (testArray q N f) (order_pos q N)
  have ht := smooth_limit hd hb f hm hs
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨c,hc,hc'⟩ := exists_between ha
    obtain ⟨ε,hε,hcap⟩ := peak_cap (b:=b) hd hc
    filter_upwards [ht.eventually (lt_mem_nhds hc'),he ε hε] with N hN hE
    exact lt_of_not_ge fun h => hN.not_ge
      (hcap _ _ _ _ (price_lub.mpr (hs N)) (hv N) h
        (fun y => by rw [abs_sub_comm]; exact hE y))
  · intro a ha
    obtain ⟨c,hc,hc'⟩ := exists_between ha
    obtain ⟨c',hc₂,hc₃⟩ := exists_between hc'
    obtain ⟨ε,hε,hcap⟩ := peak_cap (b:=b) hd hc₂
    filter_upwards [ht.eventually (gt_mem_nhds hc),he ε hε] with N hN hE
    exact lt_of_le_of_lt (hcap _ _ _ _ (hv N) (price_lub.mpr (hs N)) hN.le hE) hc₃

end Debye.Grid
