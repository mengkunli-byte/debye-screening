import DBForecastMGF
open Finset MeasureTheory ProbabilityTheory
noncomputable section
namespace Debye.Grid
open Shell
structure Pavement (m L n k:ℕ) where
  q : Site k → Site n
  p : Site k → Site n
  T : Site k → Site (4*m) ↪ Site n
  a : Site k × Site k → Bool
  rep : Site n → Site k
  translated : ∀i, Translated (T i) (q i)
  buffer : ∀i, Buffer (q i) L
  near : ∀i j, shellIdx (p i) (T i j) ≤ 3*m
  smooth : ∀e∈bonds k, shellIdx (p e.1) (p e.2) ≤ m
  spread : ∀l:ℕ, 0<l → Multiplicity p (m*l) (congestion l)
  neighbor : ∀e∈bonds k, ∀j:Site m,
    T e.2 (tile m false false j) = T e.1 (tile m (a e) (!(a e)) j)
  close : ∀i:Site n, shellIdx i (p (rep i)) ≤ 10*L

end Debye.Grid

