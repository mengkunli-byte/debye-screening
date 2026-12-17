import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

/-! # Planar geometry, smooth real tests and vertex weights
The product norm is used to describe boxes, not the Dirichlet energy.
The test class is C-infinity, not C-omega.
-/
open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Debye

abbrev Plane := ℝ × ℝ

structure Square where
  center : Plane
  radius : ℝ
  pos : 0 < radius

namespace Square

def inside (q : Square) : Set Plane := {x | ‖x - q.center‖ < q.radius}
def closed (q : Square) : Set Plane := {x | ‖x - q.center‖ ≤ q.radius}
def clearance (q : Square) : ℝ := q.radius - ‖q.center‖
def exhaust : Filter Square := Filter.comap clearance atTop

theorem large (r : ℝ) : ∀ᶠ q in exhaust, r ≤ q.clearance :=
  (Filter.tendsto_comap.eventually (eventually_ge_atTop r))

instance : NeBot exhaust := by
  rw [exhaust, Filter.comap_neBot_iff]
  intro s hs
  obtain ⟨r, hr⟩ := Filter.mem_atTop_sets.mp hs
  let q : Square := ⟨0, max 1 r, lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩
  exact ⟨q, hr _ (by simp [q, clearance])⟩

theorem eventual_cover {s : Set Plane} (hs : IsCompact s) :
    ∀ᶠ q in exhaust, s ⊆ q.inside := by
  obtain ⟨B,hB⟩ := hs.isBounded.exists_norm_le
  filter_upwards [large (B+1)] with q hq x hx
  exact lt_of_le_of_lt (norm_sub_le x q.center) (by unfold clearance at hq; linarith [hB x hx])

end Square

abbrev Test := {f : Plane → ℝ // ContDiff ℝ ∞ f ∧ HasCompactSupport f}

def neutral (f : Test) : Prop := (∫ x, f.1 x) = 0

structure Weight where
  toFun : Plane → ℂ
  bdd : ∃ C : ℝ, ∀ x, ‖toFun x‖ ≤ C
  meas : Measurable toFun
  compact : HasCompactSupport toFun

instance : CoeFun Weight (fun _ => Plane → ℂ) := ⟨Weight.toFun⟩

def Weight.localTo (w : Weight) (q : Square) : Prop :=
  ∀ x, x ∉ q.closed → w x = 0

def Weight.unitBound (w : Weight) : Prop := ∀ x, ‖w x‖ ≤ 1

def Test.localTo (f : Test) (q : Square) : Prop :=
  ∀ x, x ∉ q.closed → f.1 x = 0

inductive Wall | D | N | P deriving DecidableEq

/-- A sample in cylinder coordinates. No pointwise random-field values are needed. -/
abbrev Sample := (Test → ℝ) × (Weight → ℂ)

abbrev Law := Measure Sample

def signed (z : ℂ) (s : Bool) : ℂ := if s then z else star z

def vertexProd {k : ℕ} (s : Fin k → Bool) (w : Fin k → Weight) (a : Sample) : ℂ :=
  ∏ i, signed (a.2 (w i)) (s i)

def ccov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f g : Ω → ℂ) : ℂ :=
  (∫ x, f x * g x ∂μ) - (∫ x, f x ∂μ) * (∫ x, g x ∂μ)

end Debye
