import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.NormNum

noncomputable section
namespace Debye

/-- Sum and difference split two integer lifts into a common parity
and two arbitrary integer lifts. No division in a coefficient field. -/
def parityEquiv (κ : Type) : ((κ → ZMod 2) × (κ → ℤ) × (κ → ℤ)) ≃
    ((κ → ℤ) × (κ → ℤ)) where
  toFun p := ((fun i => (p.1 i).val : κ → ℤ) + p.2.1 + p.2.2,p.2.1-p.2.2)
  invFun p := ((fun i => ((p.1 i + p.2 i : ℤ) : ZMod 2)),
    (fun i => (p.1 i + p.2 i) / 2),
    (fun i => (p.1 i + p.2 i) / 2 - p.2 i))
  left_inv := by
    rintro ⟨c,k,l⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      apply ZMod.val_injective
      apply Int.ofNat_injective
      dsimp
      rw [ZMod.val_intCast]
      have hv := (c i).val_lt
      simp only [Nat.cast_ofNat]
      omega
    · funext i
      have hv := (c i).val_lt
      dsimp
      omega
    · funext i
      have hv := (c i).val_lt
      dsimp
      omega
  right_inv := by
    rintro ⟨x,y⟩
    refine Prod.ext ?_ ?_
    · funext i
      dsimp
      rw [ZMod.val_intCast]
      norm_num
      omega
    · funext i
      dsimp
      omega

@[simp] theorem parityEquiv_apply (κ : Type)
    (c : κ → ZMod 2) (k l : κ → ℤ) :
    parityEquiv κ (c,k,l) =
      ((fun i => (c i).val : κ → ℤ) + k + l,k-l) := rfl

end Debye
#print axioms Debye.parityEquiv
