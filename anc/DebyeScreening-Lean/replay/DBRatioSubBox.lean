import DBRatioIsolated
import DBRatioWall
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace Debye.Pins
open Grid RealBox


variable {n k : ℕ} {d A t : ℝ}

lemma embedding_match (P : SquareBlock n k) (B : RealBox (Site n))
    (hs : B.bonds ⊆ bonds n)
    (he : ∀ e ∈ bonds n, e.1 ∈ P.points → e.2 ∈ P.points → e ∈ B.bonds)
    (hk : B.K = stiffness d) (ha' : ∀ i,B.activity i = A) (t : ℝ) (b : Wall) :
    Reindex.Match P.put B (box k d A t b) := by
  refine ⟨hk,fun _ => ha' _,?_⟩
  have h1 (i : Site k) : (P.put i).1.val = P.lo.1 + i.1.val := rfl
  have h2 (i : Site k) : (P.put i).2.val = P.lo.2 + i.2.val := rfl
  have hb (i j : Site k) :
      (P.put i,P.put j) ∈ bonds n ↔ (i,j) ∈ bonds k := by
    simp only [mem_bonds,step,h1,h2]
    omega
  ext ⟨i,j⟩
  change (i,j) ∈ B.bonds.filter (fun e => e.1 ∈ P.points ∧ e.2 ∈ P.points) ↔
    (i,j) ∈ (bonds k).map (Reindex.edges P.put)
  rw [mem_filter,mem_map]
  constructor
  · rintro ⟨h,hi,hj⟩
    change i ∈ univ.map P.put at hi
    change j ∈ univ.map P.put at hj
    obtain ⟨x,_,rfl⟩ := mem_map.mp hi
    obtain ⟨y,_,rfl⟩ := mem_map.mp hj
    exact ⟨(x,y),(hb x y).mp (hs h),rfl⟩
  · rintro ⟨⟨x,y⟩,h,hxy⟩
    change (P.put x,P.put y) = (i,j) at hxy
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxy
    have hi : P.put x ∈ P.points := mem_map_of_mem _ (mem_univ _)
    have hj : P.put y ∈ P.points := mem_map_of_mem _ (mem_univ _)
    exact ⟨he _ ((hb x y).mpr h) hi hj,hi,hj⟩

lemma subbox_loss (P : SquareBlock n k) (B : RealBox (Site n))
    (hd : 0 < d) (ha : 0 ≤ A) (ht : 0 < t)
    (hs : B.bonds ⊆ bonds n)
    (he : ∀ e ∈ bonds n, e.1 ∈ P.points → e.2 ∈ P.points → e ∈ B.bonds)
    (hm : ∀ i,B.mass i=t) (hk : B.K = stiffness d) (ha' : ∀ i,B.activity i = A)
    (u : Heights n) (hu : ∀ i ∉ P.points,u i=0) {L : ℝ → ℝ} (hL : Admissible L) :
    (∫ x,L (fieldSum u x) ∂B.law) ≤
      ∫ x,L (fieldSum (u ∘ P.put) x) ∂(box k d A t .N).law := by
  have hw : Warm B := ⟨by rw [hk]; exact stiffness_pos hd,fun i => (hm i).symm ▸ ht,
    fun i => (ha' i).symm ▸ ha⟩
  have h := hw.within P.points
  have hr : Restore (within B P.points) B :=
    restore_of h.ground hw.ground hw.pos rfl rfl (filter_subset _ _) (fun _ => le_rfl)
  have hj := (isolates_within B P.points).split
  rw [show univ \ P.points = P.pointsᶜ by ext; simp] at hj
  have hf (x y : Heights n) (hy : ∀ i ∈ P.points,x i=y i) :
      L (fieldSum u x) = L (fieldSum u y) := by
    unfold fieldSum
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ P.points
    · rw [hy i hi]
    simp [hu i hi]
  have hmat := embedding_match P B hs he hk ha' t .N
  let X := box k d A t .N
  have hh (x : Heights k) : (within B P.points).weight (Reindex.send P.put x) =
      Real.exp (B.phaseSum 0 - X.phaseSum 0) * X.weight x := by
    rw [SquareBlock.points,weight,weight,←Real.exp_add,Reindex.energy P.put hmat]
    change Real.exp (B.phaseSum (Reindex.send P.put x) - _) = _
    rw [Reindex.phase P.put B X hmat.act x]
    have heq (i : Site k) : B.mass (P.put i)=X.mass i := by simp [hm,X,box]
    simp_rw [heq]
    unfold q
    congr 1
    ring
  refine (hr.loss u hL).trans_eq ?_
  rw [hj.eval h.ground h.pos hf (Mass.loss_int_box _ h.ground u hL)]
  refine (Reindex.probe_renamed P.put _ (Real.exp_pos _).ne' hh (fun x => L (fieldSum u x))).trans ?_
  have heq (x : Heights k) : fieldSum u (Reindex.send P.put x) = fieldSum (u ∘ P.put) x :=
    Reindex.support_sum P.put (fun i a => u i*a) (by intro; simp) x
  simp_rw [heq]
  rfl

theorem subbox (P : SquareBlock n k) (B : RealBox (Site n))
    (hd : 0 < d) (ha : 0 ≤ A) (ht : 0 < t)
    (hs : B.bonds ⊆ bonds n)
    (he : ∀ e ∈ bonds n, e.1 ∈ P.points → e.2 ∈ P.points → e ∈ B.bonds)
    (hm : ∀ i,B.mass i=t) (hk : B.K = stiffness d) (ha' : ∀ i,B.activity i = A)
    {S : Finset (Site n)} (hS : S ⊆ P.points) :
    (∫ x,(∑ i ∈ S,x i)^2 ∂B.law) ≤
      ∫ x,(fieldSum (fun i => if P.put i ∈ S then 1 else 0) x)^2 ∂(box k d A t .N).law := by
  let u := fun i => if i ∈ S then (1:ℝ) else 0
  have h := subbox_loss P B hd ha ht hs he hm hk ha' u
    (fun i hi => by simp [u,show i ∉ S from fun h => hi (hS h)]) square_ok
  have heq (x : Heights n) : fieldSum u x = ∑ i ∈ S,x i := by
    simp [fieldSum,u,ite_mul]
  simp_rw [heq] at h
  exact h

end Debye.Pins
