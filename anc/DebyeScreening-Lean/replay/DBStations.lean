import DBPath

/-!
# Four separated tests at every usable level

A station is specified by a horizontal centre, a scale and a line through
a common base point. Small changes of slope and base height are allowed.
-/
noncomputable section
open Finset
namespace Debye.Cross

def station (a r : ℕ) (b : Bool) (k : Fin 4) : ℕ :=
  if b then a + (k.val+1)*(r/10) else a + r - (k.val+1)*(r/10)

lemma station_aux {r : ℕ} (hr : 2000 ≤ r) (k : Fin 4) :
    r ≤ 12*((k.val+1)*(r/10)) ∧ 5*((k.val+1)*(r/10)) ≤ 2*r := by
  have hl := Nat.mul_le_mul_right (r/10) (show 1 ≤ k.val+1 by omega)
  have hu := Nat.mul_le_mul_right (r/10) (show k.val+1 ≤ 4 by omega)
  omega

lemma station_bounds (a : ℕ) {r : ℕ} (hr : 2000 ≤ r) (b : Bool) (k : Fin 4) :
    12*a+r ≤ 12*station a r b k ∧
    12*station a r b k+r ≤ 12*(a+r) := by
  have hh := station_aux hr k
  unfold station
  split <;> omega

lemma station_other (a : ℕ) {r : ℕ} (hr : 2000 ≤ r) (b : Bool) (k : Fin 4)
    {x : ℕ} (hl : a+half r b ≤ x) (hu : x ≤ a+half r b + r/2) :
    12*station a r b k + r ≤ 12*x ∨ 12*x + r ≤ 12*station a r b k := by
  have hh := station_aux hr k
  cases b <;> simp only [half, station, Bool.false_eq_true, ite_false, ite_true] at * <;> omega

lemma station_dist (a : ℕ) {r : ℕ} (hr : 2000 ≤ r) (b : Bool) {k l : Fin 4}
    (h : k < l) :
    12*station a r b k + r ≤ 12*station a r b l ∨
    12*station a r b l + r ≤ 12*station a r b k := by
  have hh := station_aux hr l
  have hu := Nat.mul_le_mul_right (r/10) (show k.val+1+1 ≤ l.val+1 by omega)
  rw [Nat.add_mul, Nat.one_mul] at hu
  unfold station
  split <;> omega

structure Strip where
  a : ℕ
  y : ℝ
  s : ℝ
  x : ℕ
  r : ℕ

def Strip.center (D : Strip) := D.y + ((D.x:ℝ)-D.a)*D.s

def Strip.Inside (D : Strip) (η : ℝ) (z : Cell) : Prop :=
  |(z.1:ℝ)-D.x| ≤ 3*D.r/1000 ∧ |(z.2:ℝ)-D.center| ≤ 3*D.r/1000 ∧
    |off D.a D.y D.s z| ≤ 11*η*D.r

def Strip.Crossed (D : Strip) (η : ℝ) (w : ℕ → Cell) (n : ℕ) : Prop :=
  ∃ i ≤ n, ∃ j ≤ n, (D.r:ℝ)/2000 ≤ dist (w i) (w j) ∧
    ∀ l, Between i j l → D.Inside η (w l)

def Strip.Apart (D F : Strip) : Prop :=
  (D.r:ℝ)+F.r ≤ 24*|(D.x:ℝ)-F.x|

lemma Strip.apart_symm {D F : Strip} (hh : D.Apart F) : F.Apart D := by
  simpa only [Apart, add_comm, abs_sub_comm] using hh

lemma Strip.apart_of {D F : Strip} (hs : F.r ≤ D.r)
    (hd : 12*D.x+D.r ≤ 12*F.x ∨ 12*F.x+D.r ≤ 12*D.x) :
    D.Apart F := by
  unfold Apart
  have hh : (F.r:ℝ) ≤ D.r := by exact_mod_cast hs
  rcases hd with hd|hd
  · have hh' : 12*(D.x:ℝ)+D.r ≤ 12*F.x := by exact_mod_cast hd
    linarith [neg_le_abs ((D.x:ℝ)-F.x)]
  · have hh' : 12*(F.x:ℝ)+D.r ≤ 12*D.x := by exact_mod_cast hd
    linarith [le_abs_self ((D.x:ℝ)-F.x)]

def stripAt (a r : ℕ) (w : ℕ → Bool) (L : ℕ) (y : ℝ) (s : ℕ → ℝ)
    (i : ℕ) (k : Fin 4) : Strip :=
  ⟨loc a r w L, y, s i, station (loc a r w i) (r/2^i) (w i) k, r/2^i⟩

lemma apart_lt (a r : ℕ) (w : ℕ → Bool) (L : ℕ) (y : ℝ) (s : ℕ → ℝ)
    {i j : ℕ} (h : i < j) (k l : Fin 4) (hr : 2000 ≤ r/2^j) :
    (stripAt a r w L y s i k).Apart (stripAt a r w L y s j l) := by
  have hu := loc_sub a r w (show i+1 ≤ j from h)
  rw [loc, div_succ] at hu
  have hb := station_bounds (loc a r w j) hr (w j) l
  have hw := loc_sub a r w h.le
  exact Strip.apart_of (by change r/2^j ≤ r/2^i; omega)
    (station_other (loc a r w i) (by omega : 2000 ≤ r/2^i) (w i) k
      (x := station (loc a r w j) (r/2^j) (w j) l) (by omega) (by omega))

lemma apart_ne (a r : ℕ) (w : ℕ → Bool) (L : ℕ) (y : ℝ) (s : ℕ → ℝ)
    {i j : ℕ} {k l : Fin 4} (h : (i,k) ≠ (j,l))
    (hi : 2000 ≤ r/2^i) (hj : 2000 ≤ r/2^j) :
    (stripAt a r w L y s i k).Apart (stripAt a r w L y s j l) := by
  rcases lt_trichotomy i j with ht|rfl|ht
  · exact apart_lt _ _ _ _ _ _ ht _ _ hj
  · rcases lt_trichotomy k l with ht|rfl|ht
    · exact Strip.apart_of le_rfl (station_dist (loc a r w i) hi (w i) ht)
    · contradiction
    · exact Strip.apart_symm (Strip.apart_of le_rfl (station_dist (loc a r w i) hi (w i) ht))
  · exact Strip.apart_symm (apart_lt _ _ _ _ _ _ ht _ _ hi)

namespace Gauge
variable {E : Finset Cell} {G : Gauge} {a r : ℕ}

lemma Flat.adjust (hf : G.Flat E a r)
    {x : ℕ} (hx : a ≤ x) (hx' : x ≤ a+r)
    {y s : ℝ} (hy : |y-height E x| ≤ G.η*r)
    (hs : |s-slope (height E) a r| ≤ G.η)
    (z : Cell) (hz : a ≤ z.1) (hz' : z.1 ≤ a+r) :
    |off x y s z - off a (height E a) (slope (height E) a r) z| ≤ 3*G.η*r := by
  have hv : |(z.1:ℝ)-x| ≤ (r:ℝ) := by
    rw [abs_sub_le_iff]
    constructor <;> rw [sub_le_iff_le_add]
    · exact_mod_cast (show z.1 ≤ r+x by omega)
    · exact_mod_cast (show x ≤ r+z.1 by omega)
  have hp : |((z.1:ℝ)-x)*(s-slope (height E) a r)| ≤ (r:ℝ)*G.η := by
    rw [abs_mul]
    exact mul_le_mul hv hs (abs_nonneg _) (by positivity)
  unfold off
  have hch := abs_le.mp (hf.line x hx hx')
  unfold err at hch
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp hy, abs_le.mp hp]

lemma Flat.crossed {w : ℕ → Cell} {n : ℕ} (hf : G.Flat (Active w n) a r) (hw : Walk w n)
    (small : G.η ≤ 1/2000) (hs : 2*(1+G.M) ≤ G.η*r) (hr : 2000 ≤ r)
    {u v : Cell} (hu : u ∈ Active w n) (hv : v ∈ Active w n) (ha : u.1 ≤ a)
    (hb : a+r ≤ v.1)
    {x : ℕ} (hx : a ≤ x) (hx' : x ≤ a+r)
    {y s : ℝ} (hy : |y-height (Active w n) x| ≤ G.η*r)
    (hσ : |s-slope (height (Active w n)) a r| ≤ G.η)
    (b : Bool) (k : Fin 4) :
    Strip.Crossed ⟨x,y,s,station a r b k,r⟩ G.η w n := by
  let c := station a r b k
  let E := Active w n
  let z : Cell := (c, floorY E c)
  have h₀ := station_bounds a hr b k
  change 12*a+r ≤ 12*c ∧ 12*c+r ≤ 12*(a+r) at h₀
  have hl : 12*(a:ℝ)+r ≤ 12*c := by exact_mod_cast h₀.1
  have hu' : (u.1:ℝ) ≤ a := by exact_mod_cast ha
  have hh : 12*(c:ℝ)+r ≤ 12*((a:ℝ)+r) := by exact_mod_cast h₀.2
  have hr' : (2000:ℝ) ≤ r := by exact_mod_cast hr
  have hm : z ∈ E :=
    (connected_walk w n hw).over hu hv (by omega) (by omega)
  have hg : gap E z = 0 := sub_self _
  have had := hf.adjust hx hx' hy hσ z (by change a ≤ c; omega) (by change c ≤ a+r; omega)
  have hoff := hf.offset z (by change a ≤ c; omega) (by change c ≤ a+r; omega)
  have hz : |off x y s z| ≤ 4*G.η*r := by
    change |_-gap E z| ≤ _ at hoff
    rw [hg,sub_zero] at hoff
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp had, abs_le.mp hoff]
  have hdist : (r:ℝ)/1000 ≤ dist z u := by
    apply le_trans _ (le_max_left _ _)
    change _ ≤ |(c:ℝ) - u.1|
    linarith [le_abs_self ((c:ℝ)-u.1)]
  obtain ⟨i,hi,j,hj,he,hd,hw'⟩ :=
    hw.initial z (r/1000) (by linarith) hm ⟨u,hu,hdist⟩
  refine ⟨i,hi,j,hj,?_,?_⟩
  · rw [he]
    change (r:ℝ)/2000 ≤ _
    linarith
  intro l hlt
  have hband (m : ℕ) (hmt : Between i j m) : a ≤ (w m).1 ∧ (w m).1 < a+r := by
    have hdc := (max_lt_iff.mp (hw' m hmt)).1
    change |(c:ℝ)-(w m).1| < _ at hdc
    have hh' := abs_lt.mp hdc
    constructor
    · exact_mod_cast (by linarith : (a:ℝ) ≤ (w m).1)
    · exact_mod_cast (by linarith : ((w m).1:ℝ) < a+(r:ℝ))
  have hne := hf.no_escape hw hs hi (show l ≤ n by unfold Between at hlt; omega)
    (by rw [he]; exact hg)
    (fun m hmt => hband m (by unfold Between at *; omega))
  have hhc := hf.adjust hx hx' hy hσ (w l) (hband l hlt).1 (hband l hlt).2.le
  have hda := max_lt_iff.mp (hw' l hlt)
  refine ⟨?_,?_,?_⟩
  · change |((w l).1:ℝ)-c| ≤ 3*(r:ℝ)/1000
    rw [abs_sub_comm]
    exact hda.1.le.trans (by linarith)
  · change |((w l).2:ℝ)-(y+((c:ℝ)-x)*s)| ≤ 3*(r:ℝ)/1000
    have hdv := abs_lt.mp hda.2
    have hhh : |(z.2:ℝ)-y-((c:ℝ)-x)*s| ≤ 4*G.η*r := hz
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp hhh, mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) r)]
  · change |off x y s (w l)| ≤ 11*G.η*r
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp hhc, abs_le.mp hne]

end Gauge
end Debye.Cross
