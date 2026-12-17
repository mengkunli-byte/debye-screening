import DBHarmonicEstimate

/-! Orthogonal splitting in a cell, without any full-rank assumption on
the field restricted to the sensor. -/
open Finset
noncomputable section
namespace Debye.Grid
open Shell
variable {n r : ℕ}

def pocket (s : Finset (Site n)) : Submodule ℝ (Heights n) where
  carrier := {x | ∀ i ∈ s, x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy i hi => by simp [hx i hi,hy i hi]
  smul_mem' := fun c _ hx i hi => by simp [hx i hi]

def flux (s : Finset (Site n)) :
    Heights n →ₗ[ℝ] Module.Dual ℝ (pocket s) where
  toFun x :=
    { toFun := fun v => pairing x v.val
      map_add' := fun y z => by
        simp only [Submodule.coe_add,Pi.add_apply,pairing,← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      map_smul' := fun c y => by
        simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
          pairing,mul_sum]
        exact sum_congr rfl fun _ _ => by ring }
  map_add' x y := by
    ext z
    simp only [LinearMap.add_apply,Pi.add_apply,LinearMap.coe_mk,AddHom.coe_mk,pairing,
      ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  map_smul' c y := by
    ext z
    simp only [LinearMap.smul_apply, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
      LinearMap.coe_mk,AddHom.coe_mk,pairing,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma pairing_diag (x : Heights n) : pairing x x = grad x := by
  simp [grad,pairing,diffCost,sq]

variable {s : Finset (Site n)} (hs : s.Nonempty)

def pocketEquiv (h : s.Nonempty) : pocket s ≃ₗ[ℝ] Module.Dual ℝ (pocket s) :=
  LinearEquiv.ofBijective ((flux s).comp (pocket s).subtype) (by
    have hinj : Function.Injective ((flux s).comp (pocket s).subtype) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro z hz
      have ht : pairing z.val z.val = 0 := DFunLike.congr_fun hz z
      rw [pairing_diag] at ht
      obtain ⟨j,hj⟩ := h
      apply Subtype.ext
      funext i
      exact (grad_zero_mean _ i ht.le).trans ((grad_zero_mean _ j ht.le).symm.trans (z.property j hj))
    exact ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hinj⟩)

def localPart (h : s.Nonempty) : Heights n →ₗ[ℝ] Heights n :=
  (pocket s).subtype.comp ((pocketEquiv h).symm.toLinearMap.comp (flux s))

def extension (h : s.Nonempty) : Heights n →ₗ[ℝ] Heights n :=
  LinearMap.id - localPart h

lemma component_value (x : Heights n) (i : Site n) (hi : i ∈ s) :
    localPart hs x i = 0 := ((pocketEquiv hs).symm (flux s x)).property i hi

lemma exterior_value (x : Heights n) (i : Site n) (hi : i ∈ s) :
    extension hs x i = x i := by
  change x i - localPart hs x i = x i
  rw [component_value hs x i hi,sub_zero]

lemma extension_orth (x v : Heights n) (hv : ∀ i ∈ s, v i = 0) :
    pairing (extension hs x) v = 0 := by
  let z : pocket s := ⟨v,hv⟩
  have hh : flux s (localPart hs x) = flux s x := (pocketEquiv hs).apply_symm_apply _
  have ho : flux s (extension hs x) = 0 := by
    change flux s (x-localPart hs x) = 0
    rw [map_sub,hh,sub_self]
  exact DFunLike.congr_fun ho z

lemma extend_harmonic (x : Heights n) {i : Site n} {R : ℕ}
    (hi : ∀ j ∈ s, R ≤ shellIdx i j) :
    LocalHarmonic (extension hs x) i R :=
  fun v hv => extension_orth hs x v (fun j hj => hv j (hi j hj))

lemma grad_add_pair (x y : Heights n) :
    grad (x+y) = grad x + grad y + 2 * pairing x y := by
  simp only [grad,pairing,diffCost,Pi.add_apply,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma extend_split (x : Heights n) :
    grad x = grad (extension hs x) + grad (localPart hs x) := by
  have ha := grad_add_pair (extension hs x) (localPart hs x)
  rw [extension_orth hs x _ (component_value hs x), mul_zero,add_zero] at ha
  rwa [show extension hs x + localPart hs x = x from sub_add_cancel _ _] at ha

lemma extend_contract (x : Heights n) : grad (extension hs x) ≤ grad x :=
  (le_add_of_nonneg_right (grad_nonneg _)).trans (extend_split hs x).symm.le

def slotEquiv (r n : ℕ) : (Site r × Site n) ≃ Site (r*n) :=
  Equiv.ofBijective (fun a => slot a.1 a.2) (by
    refine ⟨fun a b h => Prod.ext_iff.mpr (slot_inj h), fun z => ?_⟩
    obtain ⟨i,p,h⟩ := slot_surj z
    exact ⟨(i,p),h⟩)

def inCell (i : Site r) : Heights (r*n) →ₗ[ℝ] Heights n :=
  LinearMap.pi (fun p => LinearMap.proj (slot i p))

def harmonicGrid (h : s.Nonempty) : Heights (r*n) →ₗ[ℝ] Heights (r*n) :=
  LinearMap.pi fun z =>
    let a := (slotEquiv r n).symm z
    (LinearMap.proj a.2).comp ((extension h).comp (inCell a.1))

lemma grid_coe (x : Heights (r*n)) (i : Site r) (j : Site n) :
    harmonicGrid hs x (slot i j) = extension hs (inCell i x) j := by
  change extension hs (inCell ((slotEquiv r n).symm (slotEquiv r n (i,j))).1 x)
    ((slotEquiv r n).symm (slotEquiv r n (i,j))).2 = _
  simp

lemma harmonic_cell (x : Heights (r*n)) (i : Site r) :
    inCell i (harmonicGrid hs x) = extension hs (inCell i x) :=
  funext (grid_coe hs x i)

lemma grad_adjust (x : Heights n) (c : ℝ) :
    grad (fun i => x i - c) = grad x := by
  unfold grad diffCost
  exact sum_congr rfl fun _ _ => by rw [sub_sub_sub_cancel_right]

lemma extension_const (c : ℝ) :
    extension hs (fun _ => c) = fun _ => c := by
  have hz : flux s (fun _ => c) = 0 := by
    ext v
    change pairing (fun _ => c) v.val = 0
    simp [pairing]
  have h0 : localPart hs (fun _ => c) = 0 := by
    unfold localPart
    simp only [LinearMap.comp_apply,hz,map_zero]
  change (fun _ => c) - localPart hs (fun _ => c) = _
  rw [h0,sub_zero]

lemma extension_fixes (x : Heights n) :
    extension hs (extension hs x) = extension hs x := by
  have hz : flux s (extension hs x) = 0 := by
    ext v
    exact extension_orth hs x v.val v.property
  have h0 : localPart hs (extension hs x) = 0 := by
    unfold localPart
    simp only [LinearMap.comp_apply,hz,map_zero]
  change extension hs x - localPart hs (extension hs x) = _
  rw [h0,sub_zero]

end Debye.Grid

