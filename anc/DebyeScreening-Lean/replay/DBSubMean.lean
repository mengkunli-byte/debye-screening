import DBSubGeom

/-! An absolute L¹-to-point bound for a nonnegative subharmonic function
on a lattice square. The proof chooses a distance-weighted maximum and
uses one truncated walk, with a quadratic penalty in place of stopping. -/
open Finset
noncomputable section
namespace Debye
open Walk

theorem submean (f : ℤ → ℤ → ℝ) (N : ℕ)
    (h0 : ∀ x ∈ Icc (-(N:ℤ)) N,∀ y ∈ Icc (-(N:ℤ)) N,0 ≤ f x y)
    (hs : ∀ x ∈ Ioo (-(N:ℤ)) N,∀ y ∈ Ioo (-(N:ℤ)) N,
      4*f x y ≤ f (x+1) y + f x (y+1) + f x (y-1) + f (x-1) y) :
    (N:ℝ)^2*f 0 0 ≤ 512 * (∑ x ∈ Icc (-(N:ℤ)) N,∑ y ∈ Icc (-(N:ℤ)) N,f x y) := by
  let S := Icc (-(N:ℤ)) N
  have ho : (0:ℤ) ∈ S := by simp [S]
  let F := fun (z : ℤ × ℤ) => (depth N z.1 z.2:ℝ)^2 * f z.1 z.2
  have ho' : ((0:ℤ),(0:ℤ)) ∈ S ×ˢ S := mem_product.mpr ⟨ho,ho⟩
  obtain ⟨⟨a,b⟩,hp,hm⟩ := exists_max_image (S ×ˢ S) F ⟨_,ho'⟩
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  have hg : (N:ℝ)^2 * f 0 0 ≤ (depth N a b:ℝ)^2*f a b := by
    simpa [F,depth] using hm _ ho'
  apply hg.trans
  have hF := h0 _ ha _ hb
  by_cases hd : 4 ≤ depth N a b
  · let g := window f N
    let u := fun i j => min (g i j) (4*f a b)
    have hga : 0 ≤ (depth N a b:ℝ)^2 := sq_nonneg _
    have hu : u a b = f a b := by
      dsimp only [u,g,window]
      rw [ite_eq_left ⟨ha,hb⟩,min_eq_left (by linarith)]
    have hn x y : 0 ≤ g x y := by
      dsimp only [g,window];split
      · next h => exact h0 _ h.1 _ h.2
      · exact le_rfl
    have ht (x y : ℤ) (h : x ∉ S ∨ y ∉ S) : g x y = 0 := by
      dsimp only [g,window]
      exact ite_eq_right (show ¬ (x ∈ S ∧ y ∈ S) by tauto)
    have hsup (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
        (depth N x y:ℝ)^2 * f x y ≤ (depth N a b:ℝ)^2*f a b :=
      hm (x,y) (mem_product.mpr ⟨hx,hy⟩)
    have kk := middle (f:=u) (a:=a) (b:=b) hga hn (fun _ _ => min_le_left _ _)
      (by rwa [hu]) (fun _ _ => by rw [hu]; exact min_le_right _ _)
      (keep hd h0 hs hsup) ht
    rw [hu] at kk
    have he : (∑ i ∈ S,∑ j ∈ S,g i j) = ∑ i ∈ S,∑ j ∈ S,f i j :=
      sum_congr rfl fun i hi => sum_congr rfl fun j hj => ite_eq_left ⟨hi,hj⟩
    rwa [he] at kk
  have hn : 0 ≤ depth N a b := by
    simp only [S,mem_Icc] at ha hb
    simp only [depth,abs_eq_max_neg];omega
  have hu : (depth N a b:ℝ)^2 ≤ 512 :=
    (pow_le_pow_left₀ (by exact_mod_cast hn) (show (depth N a b:ℝ) ≤ 4 from by exact_mod_cast (not_le.mp hd).le) 2).trans
      (by norm_num)
  apply (mul_le_mul_of_nonneg_right hu hF).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (single_le_sum (h0 a ha) hb).trans
    (single_le_sum (fun i hi => sum_nonneg (h0 i hi)) ha)

end Debye
