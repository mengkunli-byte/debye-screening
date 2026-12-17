import DBDiffEnergy
import DBGreenBase

/-! Oriented copies of the interior bonds inject into the full array
of two forward differences per site. We only need an upper estimate on
the trial energy, also at free walls. -/
open MeasureTheory Filter Topology Finset
noncomputable section
namespace Debye.Grid
variable {n : ℕ}

def pick (o : Plane) (a : ℝ) (f : Test) : Heights n :=
  fun i => f.1 (location o a i)
def orient (p : Site n × Site n) : Site n × Bool :=
  (p.1, decide (p.1.1.val+1 = p.2.1.val))
def axis (b : Bool) : Plane := if b then Test.e₁ else Test.e₂

lemma orient_inj : Set.InjOn (orient (n:=n)) (↑(bonds n) : Set _) := by
  rintro ⟨x,y⟩ hp ⟨z,w⟩ hq h
  simp only [orient,Prod.mk.injEq,decide_eq_decide] at h
  obtain ⟨rfl,h⟩ := h
  simp only [mem_coe,mem_bonds,step] at hp hq
  have h1 : y.1.val=w.1.val := by omega
  have h2 : y.2.val=w.2.val := by omega
  exact Prod.ext rfl (Prod.ext (Fin.ext h1) (Fin.ext h2))

lemma next_loc (o : Plane) (a : ℝ) (p : Site n × Site n) (hp : p ∈ bonds n) :
    location o a p.2 = location o a p.1 + a • axis (orient p).2 := by
  rcases mem_bonds p |>.mp hp with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · simp only [orient,axis,h₁,decide_true,ite_true]
    ext <;> simp [location,Test.e₁,←h₁,←h₂]
    ring
  · have hn : ¬p.1.1.val+1=p.2.1.val := by omega
    simp only [orient,axis,hn,decide_false,Bool.false_eq_true,ite_false]
    ext <;> simp [location,Test.e₂,←h₁,←h₂]
    ring

lemma bond_upper (o : Plane) {a : ℝ} (ha : 0 < a) (f : Test) :
    (∑ p ∈ bonds n, (pick o a f p.1 - pick o a f p.2)^2) ≤
      a^2 * ∑ i : Site n,(fd f Test.e₁ a (location o a i))^2 +
      a^2 * ∑ i : Site n,(fd f Test.e₂ a (location o a i))^2 := by
  let G (x : Site n × Bool) := a^2 * (fd f (axis x.2) a (location o a x.1))^2
  have he (p : Site n × Site n) (hp : p ∈ bonds n) :
      (pick o a f p.1 - pick o a f p.2)^2 ≤ G (orient p) := by
    unfold pick G
    rw [next_loc o a p hp]
    change _ ≤ a^2*(fd f (axis (orient p).2) a (location o a p.1))^2
    unfold fd
    apply le_of_eq
    field_simp
    ring
  refine (sum_le_sum_of_injOn orient orient_inj (subset_univ _) he
    (fun x _ _ => by unfold G; positivity)).trans (le_of_eq ?_)
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,G,axis,ite_true,Bool.false_eq_true,ite_false,
    sum_add_distrib,← mul_sum,mul_add]

def forward (q : Square) (d : ℝ) (f : Test) (N : ℕ) :=
  stiffness d * (mesh N ^ 2 * ∑ i : Site (order q N),
    (fd f Test.e₁ (mesh N) (location q.center (mesh N) i))^2 +
    mesh N ^ 2 * ∑ i : Site (order q N),
    (fd f Test.e₂ (mesh N) (location q.center (mesh N) i))^2)

lemma forward_limit (q : Square) (d : ℝ) (f : Test) :
    Tendsto (forward q d f) atTop (𝓝 (energy d q.inside f)) := by
  change Tendsto _ _ (𝓝 (stiffness d * ∫ x in q.inside,
    ((f.dir Test.e₁).1 x)^2 + ((f.dir Test.e₂).1 x)^2))
  rw [integral_add (f.dir Test.e₁).integrable_sq.integrableOn
    (f.dir Test.e₂).integrable_sq.integrableOn]
  exact ((fd_sum q f Test.e₁).add (fd_sum q f Test.e₂)).const_mul _

end Debye.Grid
