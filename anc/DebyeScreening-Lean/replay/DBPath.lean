import DBDyadic

/-!
# From a flat interval to a genuine path in a strip

All subpaths are contiguous intervals in the time ordering of the given
walk. In particular no edge is inserted between distinct visits to a cell.
-/
noncomputable section
open Finset
namespace Debye.Cross

variable {w : ℕ → Cell} {n : ℕ}

def Active (w : ℕ → Cell) (n : ℕ) : Finset Cell := (range (n+1)).image w

def Walk (w : ℕ → Cell) (n : ℕ) : Prop := ∀ i < n, Adj (w i) (w (i+1))

def Between (i j k : ℕ) : Prop := min i j ≤ k ∧ k ≤ max i j

lemma step_between {i j u v : ℕ} (P : ℕ → Prop)
    (hi : P i) (hj : ¬P j) (hu : u = min i j) (hv : v = max i j) :
    ∃ a b : ℕ, u ≤ a ∧ a ≤ v ∧ u ≤ b ∧ b ≤ v ∧
    a ≤ b+1 ∧ b ≤ a+1 ∧ P a ∧ ¬P b := by
  by_contra hno
  have iff' (x : ℕ) (hx : u ≤ x) (hx' : x < v) : P x ↔ P (x+1) := by
    constructor
    · exact fun h => by
        by_contra hn
        exact hno ⟨x,x+1,hx,hx'.le,by omega,hx',by omega,le_rfl,h,hn⟩
    · intro h
      by_contra hn
      exact hno ⟨x+1,x,by omega,hx',hx,hx'.le,le_rfl,by omega,h,hn⟩
  have all' (x : ℕ) (hx : u ≤ x) (hx' : x ≤ v) : P u ↔ P x := by
    induction x, hx using Nat.le_induction with
    | base => rfl
    | succ x h ih => exact (ih (by omega)).trans (iff' _ h hx')
  exact hj ((all' j (by omega) (by omega)).mp ((all' i (by omega) (by omega)).mpr hi))

lemma Walk.near (hw : Walk w n) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (h₁ : i ≤ j+1) (h₂ : j ≤ i+1) : Adj (w i) (w j) := by
  rcases lt_trichotomy i j with h|rfl|h
  · rw [show j = i+1 by omega]
    exact hw _ (by omega)
  · unfold Adj; omega
  · rw [show i = j+1 by omega]
    obtain ⟨a,b,c,d⟩ := hw j (by omega)
    exact ⟨b,a,d,c⟩

def dist (z v : Cell) : ℝ :=
  max |(z.1:ℝ) - v.1| |(z.2:ℝ) - v.2|

lemma adj_change {u v : Cell} (ha : Adj u v) :
    |(u.1:ℝ) - v.1| ≤ 1 ∧ |(u.2:ℝ) - v.2| ≤ 1 := by
  obtain ⟨e,f,g,h⟩ := ha
  constructor <;> rw [abs_sub_le_iff] <;> constructor <;> rw [sub_le_iff_le_add'] <;>
    first | exact_mod_cast e | exact_mod_cast f | exact_mod_cast g | exact_mod_cast h

lemma dist_adj {u v : Cell} (ha : Adj u v) (z : Cell) :
    dist z v ≤ dist z u + 1 := by
  obtain ⟨e,f⟩ := adj_change ha
  apply max_le
  · exact (abs_sub_le _ (u.1:ℝ) _).trans (add_le_add (le_max_left _ _) e)
  · exact (abs_sub_le _ (u.2:ℝ) _).trans (add_le_add (le_max_right _ _) f)

lemma Walk.initial (hw : Walk w n) (z : Cell) (T : ℝ) (hT : 0 < T)
    (hz : z ∈ Active w n) (hf : ∃ v ∈ Active w n, T ≤ dist z v) :
    ∃ i ≤ n, ∃ j ≤ n, w i = z ∧ T-1 ≤ dist z (w j) ∧
       ∀ l, Between i j l → dist z (w l) < T := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  obtain ⟨v,hv,hv'⟩ := hf
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  have h₁ := mem_range.mp hi
  have h₂ := mem_range.mp hj
  let P := fun t => ∀ l, Between i t l → dist (w i) (w l) < T
  have hpi : P i := by
    intro l hl
    unfold Between at hl
    simp [show l=i by omega, dist, hT]
  have hpj : ¬P j := fun h => (not_lt.mpr hv') (h j (by unfold Between; omega))
  obtain ⟨a,b,hu₁,hv₁,hu₂,hv₂,hab,hba,pa,pb⟩ := step_between P hpi hpj rfl rfl
  have hb : T ≤ dist (w i) (w b) := by
    by_contra! he
    apply pb
    intro l hl
    rcases eq_or_ne l b with rfl|hn
    · exact he
    · exact pa l (by unfold Between at *; omega)
  have ha := dist_adj (hw.near (by omega) (by omega) hab hba) (w i)
  exact ⟨i,by omega,a,by omega,rfl,by linarith,pa⟩

def off (a : ℕ) (b s : ℝ) (z : Cell) :=
  (z.2:ℝ) - b - ((z.1:ℝ)-a)*s

lemma off_adj {u v : Cell} (ha : Adj u v) {s M : ℝ} (hs : |s| ≤ M) (a : ℕ) (b : ℝ) :
    off a b s v - off a b s u ≤ 1+M := by
  obtain ⟨h₁,h₂⟩ := adj_change ha
  have hc : ((u.1:ℝ)-v.1)*s ≤ M := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul h₁ hs (abs_nonneg _) zero_le_one).trans (by simp)
  have hd := (abs_sub_le_iff.mp h₂).2
  unfold off
  linarith

namespace Gauge
variable {G : Gauge} {a r : ℕ}

lemma Flat.offset {E : Finset Cell} (hg : G.Flat E a r)
    (z : Cell) (hz : a ≤ z.1) (hz' : z.1 ≤ a+r) :
    |off a (height E a) (slope (height E) a r) z - gap E z| ≤ G.η*r := by
  convert hg.line z.1 hz hz' using 2
  unfold off gap err
  ring

lemma Flat.no_escape (hg : G.Flat (Active w n) a r) (hw : Walk w n)
    (hs : 2*(1+G.M) ≤ G.η*r) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (hz : gap (Active w n) (w i) = 0)
    (hx : ∀ l, Between i j l → a ≤ (w l).1 ∧ (w l).1 < a+r) :
    |off a (height (Active w n) a) (slope (height (Active w n)) a r) (w j)| ≤ 8*G.η*r := by
  let E := Active w n
  let f := off a (height E a) (slope (height E) a r)
  have hgap (l : ℕ) (hl : Between i j l) : |f (w l) - gap E (w l)| ≤ G.η*r :=
    hg.offset _ (hx l hl).1 (hx l hl).2.le
  have h₀ : (w j) ∈ E := mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩
  have hn : 0 ≤ gap E (w j) := sub_nonneg.mpr (Nat.cast_le.mpr (floorY_le h₀))
  have hp := G.Mpos
  have h₁ := abs_le.mp (hgap j (by unfold Between; omega))
  change |f (w j)| ≤ _
  apply abs_le.mpr
  refine ⟨by linarith,?_⟩
  by_contra! hf
  have hstart := (abs_le.mp (hgap i (by unfold Between; omega))).2
  change gap E _ = 0 at hz
  let S := extra E G.η a r
  let t := fun k : ℕ => 6*G.η*r + k*(1+G.M)
  have witness (k : ℕ) (hk : k ∈ range (S.card+1)) :
      ∃ v ∈ S, t k ≤ f v ∧ f v < t k + (1+G.M) := by
    have hk' : (k:ℝ) ≤ S.card := by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hk))
    have htk : 6*G.η*r ≤ t k := by
      unfold t
      exact le_add_of_nonneg_right (by positivity)
    have htk' : t k ≤ (13/2)*G.η*r := by
      have ht : 2*(1+G.M)*(S.card:ℝ) < G.η*r := hg.thin
      unfold t
      linarith [mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ 1+G.M)]
    obtain ⟨u,v,hu,hu',hv,hv',h₁,h₂,he,hf'⟩ :=
      step_between (fun l => f (w l) < t k) (i:=i) (j:=j)
        (by linarith) (by simp only [not_lt]; linarith) rfl rfl
    have hng : t k ≤ f (w v) := le_of_not_gt hf'
    have hstep : f (w v)-f (w u) ≤ 1+G.M :=
      off_adj (hw.near (by omega) (by omega) h₁ h₂) hg.slope_le _ _
    have hbound : f (w v) < t k + (1+G.M) := by linarith
    have hhh := abs_le.mp (hgap v ⟨hv,hv'⟩)
    have hxv := hx v ⟨hv,hv'⟩
    refine ⟨w v, mem_filter.mpr ⟨mem_filter.mpr ⟨?_,hxv.1,hxv.2,?_⟩,?_⟩,hng,hbound⟩
    · exact mem_image.mpr ⟨v,mem_range.mpr (by omega),rfl⟩
    · linarith
    · linarith
  choose! z hmem hlo hhi using witness
  have hinc {k l : ℕ} (hk : k ∈ range (S.card+1)) (hl : l ∈ range (S.card+1))
      (hkl : k < l) : f (z k) < f (z l) := by
    have hnat : (k:ℝ)+1 ≤ (l:ℝ) := by exact_mod_cast hkl
    have hnext : t k+(1+G.M) ≤ t l := by
      unfold t
      linarith [mul_le_mul_of_nonneg_right hnat (by positivity : 0 ≤ 1+G.M)]
    exact (hhi k hk).trans_le (hnext.trans (hlo l hl))
  have hcard : (range (S.card+1)).card ≤ S.card := by
    apply card_le_card_of_injOn z (fun k hk => hmem k hk)
    intro k hk l hl he
    rcases lt_trichotomy k l with h|h|h
    · exact False.elim ((hinc hk hl h).ne (congrArg f he))
    · exact h
    · exact False.elim ((hinc hl hk h).ne (congrArg f he.symm))
  rw [card_range] at hcard
  omega

end Gauge
end Debye.Cross
