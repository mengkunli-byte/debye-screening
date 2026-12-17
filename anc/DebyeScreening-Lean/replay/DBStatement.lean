import DBProbe
import DBCylinder
import DBHilbertSpec
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Fully quantified Debye screening targets

These are *statements*, not proof certificates. They do not take convergence,
a correlation inequality, existence of an infinite-volume Gibbs state, an
identification with the plasma, or a decay rate as an assumption.
Only the finite-volume definitions of DBProbe are used.
-/

open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Debye

abbrev Family := Wall → Square → Law
abbrev Partitions := Wall → Square → ℝ

def RealField (f : Test) (a : Sample) : ℝ := a.1 f
def Vertex (w : Weight) (s : Bool) (a : Sample) : ℂ := signed (a.2 w) s

def boxLocal (q : Square) (i : {f : Test // Test.localTo f q}) : Sample → ℝ :=
  RealField i.1

/-- Bounded, measurable functions of the field on the square. -/
def IsLocal (q : Square) (F : Sample → ℂ) : Prop :=
  Measurable[obsSpace (boxLocal q)] F

def Separated (q r : Square) (D : ℝ) : Prop :=
  ∀ x ∈ q.closed, ∀ y ∈ r.closed, D ≤ sep x y

def UnitPair (q r : Square) (D : ℝ) : Prop :=
  q.radius = 1/2 ∧ r.radius = 1/2 ∧ 10 ≤ D ∧ Separated q r D

/-- Joint convergence is tested on finite vectors, not on individual moments.
The law on all coordinates is common to all three limits. -/
def finiteView {n m : ℕ} (f : Fin n → Test) (w : Fin m → Weight) (a : Sample) :
    (Fin n → ℝ) × (Fin m → ℂ) := (fun i => a.1 (f i), fun i => a.2 (w i))

def Joint (b : Wall) (ν : Square → Law) (μ : Law) : Prop :=
  ∀ (n m : ℕ) (f : Fin n → Test) (w : Fin m → Weight),
    (b = .D ∨ ∀ i, neutral (f i)) →
    ∀ (G : ((Fin n → ℝ) × (Fin m → ℂ)) → ℝ),
      Continuous G → (∃ M, ∀ x, |G x| ≤ M) →
      Tendsto (fun q => ∫ a, G (finiteView f w a) ∂ν q)
        Square.exhaust (𝓝 (∫ a, G (finiteView f w a) ∂μ))

def VertexMoments (ν : Square → Law) (μ : Law) : Prop :=
  ∀ (k : ℕ) (s : Fin k → Bool) (w : Fin k → Weight),
    Integrable (vertexProd s w) μ ∧
    (∀ q, Integrable (vertexProd s w) (ν q)) ∧
    Tendsto (fun q => ∫ a, vertexProd s w a ∂ν q)
        Square.exhaust (𝓝 (∫ a, vertexProd s w a ∂μ))

/-- The random distribution is linear in the almost sure, test-by-test sense. -/
def RealLinear (μ : Law) : Prop :=
  ∀ f g h : Test, ∀ t : ℝ, (∀ x, h.1 x = f.1 x + t*g.1 x) →
    ∀ᵐ a ∂μ, a.1 h = a.1 f + t * a.1 g

/-- Tests and images are stated independently, so that arbitrary Euclidean
motions (including reflections) are covered without assuming a coordinate basis. -/
def EuclideanLaw (μ : Law) : Prop :=
  ∀ (T : Plane → Plane), Function.Surjective T →
    (∀ x y, sep (T x) (T y) = sep x y) →
    ∀ (I : Type) (_ : Finite I) (f g : I → Test),
      (∀ i x, (f i).1 (T x) = (g i).1 x) →
      μ.map (fun a i => a.1 (f i)) = μ.map (fun a i => a.1 (g i))

def Susceptible (μ : Law) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : Test, MemLp (RealField f) 2 μ ∧
    (∫ a, a.1 f ∂μ) = 0 ∧ (∫ a, (a.1 f)^2 ∂μ) ≤ C * ∫ x, (f.1 x)^2

def ObservableDecay (μ : Law) (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q r : Square) (D : ℝ), UnitPair q r D →
    ∀ (F G : Sample → ℂ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      IsLocal q F → IsLocal r G → (∀ a, ‖F a‖ ≤ A) → (∀ a, ‖G a‖ ≤ B) →
      ‖ccov μ F G‖ ≤ C * Real.exp (-c*D) * A * B

def VertexDecay (μ : Law) (c : ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (q r : Square) (D : ℝ), UnitPair q r D →
    ∀ (i j : ℕ), i+j ≤ k →
      ∀ (s : Fin i → Bool) (t : Fin j → Bool) (w : Fin i → Weight) (u : Fin j → Weight),
        (∀ l, Weight.localTo (w l) q ∧ Weight.unitBound (w l)) →
        (∀ l, Weight.localTo (u l) r ∧ Weight.unitBound (u l)) →
        ‖ccov μ (vertexProd s w) (vertexProd t u)‖ ≤ C * Real.exp (-c*D)

/-- One fixed mark in each window. The off-diagonal statement is a density
identity, not a claim that an unsmeared random vertex exists. -/
def PairDensity (μ : Law) (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s t : Bool, ∃ ρ : Plane × Plane → ℂ,
    ∀ (q r : Square) (D : ℝ), UnitPair q r D →
      IntegrableOn ρ (q.closed ×ˢ r.closed) ∧
      (∀ᵐ xy ∂volume.restrict (q.closed ×ˢ r.closed), ‖ρ xy‖ ≤ C * Real.exp (-c*D)) ∧
      ∀ w u : Weight, Weight.localTo w q → Weight.localTo u r →
        ccov μ (Vertex w s) (Vertex u t) =
          ∫ xy in q.closed ×ˢ r.closed, signed (w xy.1) s * signed (u xy.2) t * ρ xy

namespace Plasma

abbrev Marks (k : ℕ) := Fin k × Bool
abbrev Positions (k : ℕ) := Marks k → Plane

def config (q : Square) (k : ℕ) : Set (Positions k) :=
  {x | ∀ i, x i ∈ q.inside}

/-- Ordered pairs with exponent d instead of unordered pairs with exponent 2d. -/
def density (d : ℝ) (k : ℕ) (x : Positions k) : ℝ :=
  ∏ i, ∏ j, if i = j then 1 else sep (x i) (x j) ^ (if i.2 = j.2 then d else -d)

def term (d z : ℝ) (q : Square) (k : ℕ) : ℝ :=
  (z/2)^(2*k) / (k.factorial : ℝ)^2 * ∫ x in config q k, density d k x

def Normalizer (d z : ℝ) (q : Square) (Z : ℝ) : Prop :=
  (∀ k, IntegrableOn (density d k) (config q k)) ∧ HasSum (term d z q) Z

def marked {k : ℕ} (s : Bool) (w : Weight) (x : Positions k) : ℂ :=
  ∑ i : Fin k, signed (w (x (i,s))) s

/-- Topologically separated supports avoid the diagonal, so the same formula
for two marks is factorial even when the two signs agree. -/
def insertion (d z : ℝ) (q : Square) (ν : Law) (Z : ℝ) : Prop :=
  ∀ (s t : Bool) (w u : Weight), Disjoint (Function.support w) (Function.support u) →
    (∀ k, IntegrableOn (fun x => marked s w x * marked t u x * density d k x)
        (config q k)) ∧
    (∀ k, IntegrableOn (fun x => marked s w x * density d k x)
        (config q k)) ∧
    HasSum (fun k => (((z/2)^(2*k) / (k.factorial : ℝ)^2 : ℝ) : ℂ) *
      ∫ x in config q k, marked s w x * marked t u x * density d k x)
        (Z * (z/2 : ℂ)^2 * ∫ a, Vertex w s a * Vertex u t a ∂ν) ∧
    HasSum (fun k => (((z/2)^(2*k) / (k.factorial : ℝ)^2 : ℝ) : ℂ) *
      ∫ x in config q k, marked s w x * density d k x)
        (Z * (z/2 : ℂ) * ∫ a, Vertex w s a ∂ν)

end Plasma

def finiteFamily (d z : ℝ) (ν : Family) (Z : Partitions) : Prop :=
  ∀ b q, FiniteLaw d z b q (ν b q) (Z b q)

def identification (d z : ℝ) (ν : Family) (Z : Partitions) : Prop :=
  ∀ q, Plasma.Normalizer d z q (Z .P q) ∧ Plasma.insertion d z q (ν .P q) (Z .P q)

def DiagonalGap (μ : Law) (c : ℝ) : Prop :=
  ∀ (F : OS.Functional), OS.Cylinder F → (∫ a, F a.1 ∂μ) = 0 →
    ∀ t : ℝ, 0 ≤ t →
      ‖OS.bracket μ F (F ∘ OS.shift t)‖ ≤ ‖OS.bracket μ F F‖ * Real.exp (-c*t)

structure Bulk (μ : Law) (c : ℝ) : Prop where
  probability : IsProbabilityMeasure μ
  linear : RealLinear μ
  covariance : Susceptible μ
  euclidean : EuclideanLaw μ
  reflection : OS.RP μ
  observables : ObservableDecay μ c
  products : VertexDecay μ c
  density : PairDensity μ c
  gap : DiagonalGap μ c
  realization : OS.HilbertGap μ c

def rate (d z c₀ : ℝ) : ℝ := c₀ * z ^ ((2-d)⁻¹)

/-- Target, not a theorem declaration. Existence of the finite laws is part of
the goal. The same μ works for every choice of their sample-space realization. -/
def ScreeningTarget : Prop :=
  ∀ d : ℝ, 0 < d → d < 1 → ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ z : ℝ, 0 < z →
      (∃ (ν : Family) (Z : Partitions), finiteFamily d z ν Z) ∧
      ∃ μ : Law, Bulk μ (rate d z c₀) ∧
        ∀ (ν : Family) (Z : Partitions), finiteFamily d z ν Z →
          identification d z ν Z ∧ ∀ b, Joint b (ν b) μ ∧ VertexMoments (ν b) μ

end Debye
