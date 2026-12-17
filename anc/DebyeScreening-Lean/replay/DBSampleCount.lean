import DBSampleBase
/-! Expansion of the twelfth power. Every index appearing once kills its
monomial after averaging, regardless of dependencies among the inputs. -/
noncomputable section
open Finset
namespace Debye.Sampling
variable {κ : Type} [Fintype κ] {n : ℕ}

def repeats (n : ℕ) := (univ : Finset (Fin 12 → Fin n)).filter fun f =>
  (univ.image f).card ≤ 6

lemma repeat_count (n : ℕ) : (repeats n).card ≤ 6^12*n^6 := by
  classical
  let G : ((Fin 12 → Fin 6) × (Fin 6 → Fin n)) → (Fin 12 → Fin n) :=
    fun p => p.2 ∘ p.1
  have hs : repeats n ⊆ univ.image G := by
    intro f hf
    let S : Finset (Fin n) := univ.image f
    have hc : S.card ≤ 6 := (mem_filter.mp hf).2
    have hc' : Fintype.card S ≤ Fintype.card (Fin 6) := by
      simpa using hc
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc'
    let lift (t : Fin 12) : S := ⟨f t,mem_image_of_mem _ (mem_univ _)⟩
    let g := Function.extend e (fun i : S => (i:Fin n)) (fun _ => f 0)
    refine mem_image.mpr ⟨(e ∘ lift,g),mem_univ _,?_⟩
    exact funext fun t => e.injective.extend_apply (fun i : S => (i:Fin n)) (fun _ => f 0) (lift t)
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  simp

lemma unique_slot {f : Fin 12 → Fin n} (h : f ∉ repeats n) :
    ∃ j:Fin n, (univ.filter (fun i => f i = j)).card = 1 := by
  let S := univ.image f
  have hs : 6 < S.card := lt_of_not_ge fun h' => h (mem_filter.mpr ⟨mem_univ _,h'⟩)
  by_contra! hu
  have hh : S.card * 2 ≤ ∑ j ∈ S,(univ.filter (fun i => f i = j)).card := by
    rw [←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro j hj
    obtain ⟨t,_,he⟩ := mem_image.mp hj
    have hp := card_pos.mpr (show (univ.filter (fun i => f i = j)).Nonempty from
      ⟨t,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
    have := hu j
    omega
  have hf := sum_fiberwise_of_maps_to (s:=univ) (t:=S) (g:=f)
    (fun i _ => mem_image_of_mem _ (mem_univ _)) (fun _ => (1:ℕ))
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hf
  omega

lemma cancel_singleton (a : κ → ℝ) (hz : ∑ i,a i = 0)
    (f : Fin 12 → Fin n) (h : f ∉ repeats n) :
    (∑ w : Fin n → κ, ∏ t, a (w (f t))) = 0 := by
  obtain ⟨j,hj⟩ := unique_slot h
  obtain ⟨t,ht⟩ := card_eq_one.mp hj
  let F (i : Fin n) (b : κ) := ∏ s : Fin 12 with f s = i, a b
  have hF (w : Fin n → κ) : ∏ i,F i (w i) = ∏ t,a (w (f t)) := by
    rw [←prod_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=f) (fun _ _ => mem_univ _)
      (fun t => a (w (f t)))]
    exact prod_congr rfl fun i _ => prod_congr rfl fun s hs =>
      congrArg (fun u => a (w u)) (mem_filter.mp hs).2.symm
  simp_rw [←hF]
  rw [←Fintype.prod_sum F]
  apply prod_eq_zero (mem_univ j)
  simp only [F,ht,prod_singleton,hz]

end Debye.Sampling
