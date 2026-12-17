import DBThermo
import DBPinSlices
import DBMassRemoval
import DBMassIncrement
import DBMassTune

/-!
# Exponential screening in the full stable interval

Both limits in the mesh comparison keep the physical vessel fixed first.
The cofinal selection made *inside* the free comparison is sufficient for
the crossing argument; it does not restrict the squares in the conclusion.
See DBStatement for the definitions of the finite and limiting laws.
-/
namespace Debye
open Grid Cross
variable {d : ℝ}

theorem favourable_slices (hd : 0 < d) (hd1 : d < 1) : Slices d 1 (renorm d) := by
  obtain ⟨C,hC,h⟩ := Grid.sloss hd hd1 zero_lt_one (renorm d)
  exact Mass.slices_of hd hd1 hC h (Mass.increment hd hd1)
    (fun hA hI hε hB => Mass.tune hd hd1 hC hA hI hε hB)

theorem unit_connection_decay (hd : 0 < d) (hd1 : d < 1) :
    ∃ c : ℝ, 0 < c ∧ ConnectionDecay d 1 (renorm d) c :=
  pin_decay_slices hd hd1 zero_lt_one (favourable_slices hd hd1)

/-- Existence, common thermodynamic limit, susceptibility, exponential decay
of bounded local observables and marked products, the connected pair density,
and a positive vacuum gap with the physical scaling of the rate. -/
theorem screening : ScreeningTarget := by
  apply screening_of_two _ (fun hd hd1 => unit_connection_decay hd hd1)
  intro d z hd hd1 hz
  obtain ⟨C,hC,h,_,_⟩ := Grid.chi hd hd1 hz (renorm d)
  exact ⟨C,hC,h⟩

end Debye

#print axioms Debye.favourable_slices
#print axioms Debye.unit_connection_decay
#print axioms Debye.screening
