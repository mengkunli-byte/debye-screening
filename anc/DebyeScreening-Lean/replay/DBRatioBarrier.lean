import DBRatioPoisson
open Finset
noncomputable section
namespace Debye.Grid.Poisson

abbrev Point := ℤ × ℤ
def four (f : Point → ℝ) (i : Point) : ℝ :=
  f (i.1 + 1,i.2) + f (i.1 - 1,i.2) + f (i.1,i.2 + 1) + f (i.1,i.2 - 1)

def dist (x y : Point) : ℝ := max |(x.1:ℝ)-y.1| |(x.2:ℝ)-y.2|

theorem dist_nn (x y : Point) : 0 ≤ dist x y := le_max_of_le_left (abs_nonneg _)

lemma all_lt (i : Point) (P : Point → Prop) (h : ∀ z,dist z i ≤ 1 → P z) :
    P (i.1 + 1,i.2) ∧ P (i.1 - 1,i.2) ∧ P (i.1,i.2 + 1) ∧ P (i.1,i.2 - 1) := by
  refine ⟨h _ ?_,h _ ?_,h _ ?_,h _ ?_⟩ <;>
    simp [dist]

theorem compare {I : Finset Point} {f v : Point → ℝ}
    (hf : ∀ i ∈ I, 4*f i ≤ four f i)
    (hv : ∀ i ∈ I, four v i < 4*v i)
    (hb : ∀ i ∈ I,∀ z, dist z i ≤ 1 → z ∉ I → f z ≤ v z)
    (i : Point) (hi : i ∈ I) : f i ≤ v i := by
  obtain ⟨a,ha,he⟩ := exists_max_image I (fun i => f i-v i) ⟨i,hi⟩
  by_contra! hx
  have h : 0 < f a - v a := (sub_pos.mpr hx).trans_le (he i hi)
  have h' (z : Point) (hz : dist z a ≤ 1) : f z-v z ≤ f a-v a := by
    by_cases hu : z ∈ I
    · exact he z hu
    exact (sub_nonpos.mpr (hb a ha z hz hu)).trans h.le
  obtain ⟨h1,h2,h3,h4⟩ := all_lt a _ h'
  have H := hf a ha
  have H' := hv a ha
  unfold four at H H'
  linarith only [H,H',h1,h2,h3,h4]

def Barr (I : Finset Point) (p : Point) :=
  ∃ v : Point → ℝ, (∀ i ∈ I,four v i < 4*v i) ∧
    (∀ i ∈ I, ∀ z, dist z i ≤ 1 → 0 ≤ v z) ∧ v p = 1 ∧
    ∀ i ∈ I,v i*(1+dist i p) ≤ 8

lemma barrier {I : Finset Point} {p : Point}
    (h : ∀ i ∈ I, p.2 < i.2) : Barr I p := by
  let v (i : Point) := cap ((i.1:ℝ)-p.1) ((i.2:ℝ)-p.2)
  have hh (i : Point) (hu : i ∈ I) : (p.2:ℝ)+1 ≤ i.2 :=
    by exact_mod_cast (show p.2+1 ≤ i.2 by have := h i hu; omega)
  have hi (i : Point) (hu : i ∈ I) : 0 ≤ (i.2:ℝ)-p.2 := by linarith only [hh i hu]
  refine ⟨v,?_,?_,by simp [v],?_⟩
  · intro i hu
    simp only [four,v,Int.cast_add,Int.cast_sub,Int.cast_one]
    have he (a b : ℝ) : a+1-b = a-b+1 := by ring
    have hf (a b : ℝ) : a-1-b = a-b-1 := by ring
    rw [he,hf,he,hf]
    exact super _ _ (hi i hu)
  · intro i hu z hz
    apply nonneg
    have hn := (abs_le.mp ((le_max_right _ _).trans hz)).1
    linarith only [hh i hu,hn]
  intro i hu
  rw [dist,abs_of_nonneg (hi i hu)]
  exact upper (hi i hu)

lemma transport {I : Finset Point} {p : Point} (f : Point → Point)
    (h : Barr (I.image f) (f p))
    (hd : ∀ x z, dist (f x) (f z) = dist x z)
    (hf : ∀ i v, four (v ∘ f) i = four v (f i)) : Barr I p := by
  obtain ⟨v,hv,hb,hp,he⟩ := h
  refine ⟨v ∘ f,?_,?_,hp,?_⟩
  · intro i hi
    rw [hf]
    exact hv _ (mem_image_of_mem _ hi)
  · intro i hi z hz
    exact hb _ (mem_image_of_mem _ hi) _ (by rwa [hd])
  intro i hi
  rw [←hd]
  exact he _ (mem_image_of_mem _ hi)

lemma flip {I : Finset Point} {p : Point}
    (h : ∀ i ∈ I, i.2 < p.2) : Barr I p := by
  apply transport (fun x => (x.1,-x.2))
  · apply barrier
    simp only [forall_mem_image,neg_lt_neg_iff]
    exact h
  · intro i j
    simp only [dist,Int.cast_neg,neg_sub_neg,abs_sub_comm ((j.2):ℝ)]
  intro i v
  simp only [four,Function.comp_apply,neg_add_rev,neg_sub,neg_add_eq_sub]
  simp only [show ∀ x : ℤ, 1-x = -x+1 by intros; ring]
  ring

lemma by_axis {I : Finset Point} {p : Point}
    (h : (∀ i ∈ I,p.1 < i.1) ∨ (∀ i ∈ I,i.1 < p.1) ∨
      (∀ i ∈ I,p.2 < i.2) ∨ (∀ i ∈ I,i.2 < p.2)) : Barr I p := by
  rcases h with h|h|h|h
  · apply transport Prod.swap
    · apply barrier
      simp only [forall_mem_image]
      exact fun i hi => h i hi
    · intro i j
      exact max_comm _ _
    intro i v
    simp only [four,Function.comp_apply,Prod.swap]
    ring
  · apply transport Prod.swap
    · apply flip
      simp only [forall_mem_image]
      exact fun i hi => h i hi
    · intro i j
      exact max_comm _ _
    intro i v
    simp only [four,Function.comp_apply,Prod.swap]
    ring
  · exact barrier h
  exact flip h

theorem harmonic_bound {I : Finset Point} {p : Point} (h : Barr I p)
    {f : Point → ℝ} (hf : ∀ i ∈ I,4*f i = four f i)
    (hp : f p = 1) (hb : ∀ i, i ∉ I → i ≠ p → f i = 0)
    (i : Point) (hi : i ∈ I) : |f i| *(1+dist i p) ≤ 8 := by
  obtain ⟨v,hv,hn,hp',he⟩ := h
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg zero_le_one (dist_nn _ _)))
    (he i hi)
  apply compare (f := fun i => |f i|) _ hv _ i hi
  · intro j hj
    rw [← abs_of_pos (by norm_num : (0:ℝ)<4),← abs_mul,hf j hj]
    unfold four
    exact (abs_add_le _ _).trans (add_le_add_left
      ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
  intro j hj z hz hzi
  by_cases hu : z=p
  · simp [hu,hp,hp']
  simpa only [hb z hzi hu,abs_zero] using hn j hj z hz

end Debye.Grid.Poisson
