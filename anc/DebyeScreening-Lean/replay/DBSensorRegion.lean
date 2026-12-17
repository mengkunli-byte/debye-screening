import DBSensorUniform
open Finset
noncomputable section
namespace Debye.Grid
variable {n : ℕ}

/-- The central half is available to the Dirichlet projection. -/
def aperture (n : ℕ) : Finset (Site n) := univ.filter (fun i =>
  n/4 ≤ i.1.val ∧ i.1.val < n/4+n/2 ∧ n/4 ≤ i.2.val ∧ i.2.val < n/4+n/2)

def collarSet (n : ℕ) := (aperture n)ᶜ

def readingSites (n : ℕ) := univ.filter (fun i : Site n =>
  n/2 - n/32 ≤ i.1.val ∧ i.1.val < n/2 - n/32 + n/16 ∧
  n/2 - n/32 ≤ i.2.val ∧ i.2.val < n/2 - n/32 + n/16)

lemma aperture_count (n : ℕ) : (aperture n).card = (n/2)^2 := by
  rw [←site_card (n/2),←card_univ]
  refine card_bij (fun i hi =>
    (⟨i.1.val - n/4,?_⟩, ⟨i.2.val - n/4,?_⟩)) ?_ ?_ ?_
  · simp only [aperture, mem_filter] at hi; omega
  · simp only [aperture, mem_filter] at hi; omega
  · intro i hi; exact mem_univ _
  · intro i hi j hj he
    have h := congrArg (fun z => z.1.val) he
    have h' := congrArg (fun z => z.2.val) he
    simp only [aperture,mem_filter] at hi hj
    exact Prod.ext (Fin.ext (by dsimp at h; omega)) (Fin.ext (by dsimp at h'; omega))
  · intro i _
    refine ⟨(⟨n/4+i.1.val, by omega⟩,⟨n/4+i.2.val,by omega⟩),
       mem_filter.mpr ⟨mem_univ _,by dsimp; omega⟩,
       Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩


lemma collar_size (n : ℕ) : n^2 ≤ 2*(collarSet n).card := by
  rw [collarSet,card_compl,site_card,aperture_count]
  have h : 2*(n/2)^2 ≤ n^2 := by nlinarith only [Nat.pow_le_pow_left (Nat.div_mul_le_self n 2) 2]
  omega

lemma collar_ne (hn : 0 < n) : (collarSet n).Nonempty :=
  card_pos.mp (by nlinarith only [show 0 < n^2 by positivity,collar_size n])

lemma collar_cuts (hn : 4 ≤ n) : Cuts (collarSet n) := by
  intro i hi
  rw [collarSet,mem_compl,aperture]
  simp only [mem_filter]
  intro h
  unfold groundedEnds at hi
  split_ifs at hi <;> omega

lemma reading_dense (hn : 16 ≤ n) : n^2 ≤ 4096*(readingSites n).card := by
  let e : Site (n/16) ↪ Site n :=
    ⟨fun i => (⟨n/2 - n/32+i.1.val,by omega⟩,⟨n/2 - n/32+i.2.val,by omega⟩), by
      intro i j h
      have h₁ := congrArg (fun z : Site n => z.1.val) h
      have h₂ := congrArg (fun z : Site n => z.2.val) h
      exact Prod.ext (Fin.ext (by dsimp at h₁; omega)) (Fin.ext (by dsimp at h₂; omega))⟩
  have hh : (univ.map e) ⊆ readingSites n := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_map.mp hi
    have h : ((e x).1.val = n/2 - n/32+x.1.val) := rfl
    have k : ((e x).2.val = n/2 - n/32+x.2.val) := rfl
    exact mem_filter.mpr ⟨mem_univ _,by rw [h,k]; omega⟩
  have ht := card_le_card hh
  rw [card_map,card_univ,site_card] at ht
  have h : n ≤ 32*(n/16) := by omega
  nlinarith only [ht,Nat.pow_le_pow_left h 2]

lemma reading_visible (hn : 16 ≤ n) : Visible (collarSet n) (readingSites n) := by
  intro i hi
  refine ⟨n/64, by omega, by omega, ?_⟩
  intro j hj
  have claim (a b : ℕ) (h : n/2 - n/32 ≤ a ∧ a < n/2 - n/32 + n/16)
       (hd : Nat.dist a b < n/64) : n/4 ≤ b ∧ b < n/4+n/2 := by
    unfold Nat.dist at hd
    omega
  simp only [readingSites,mem_filter,mem_univ,true_and] at hi
  rw [collarSet,mem_compl,aperture] at hj
  by_contra! hb
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hb
  have hx := claim _ _ ⟨hi.1,hi.2.1⟩ h₁
  exact hj (mem_filter.mpr ⟨mem_univ _,hx.1,hx.2,claim _ _ hi.2.2 h₂⟩)

theorem reading_control {d d' z q : ℝ} (hd : 0 < d) (hd' : 0 < d')
    (hz : 0 < z) (hdq : d < q) (hq : q < 1) (hn : 16 ≤ n) (p : Site n) (bK : ℝ) :
    Sensor.Controlled (Sensor.harmonic (Order.geom (patchCov p (collar_ne (by omega)) hd hd'))
      (reading (readingSites n) (act d z bK (mesh n)))) (readD d d' bK z q) :=
  unit_control p _ hd hd' hz hdq hq (collar_size _) (reading_visible hn)
    (reading_dense hn) bK

end Debye.Grid

