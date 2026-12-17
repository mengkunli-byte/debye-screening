import DBPinRecord
import DBPinTrail
import DBPinPlan

/-! The historical variance bound for two full tapes of independent
ordered choices, in the real law selected by the old observations. -/
open MeasureTheory Finset
noncomputable section
namespace Debye.Pins

lemma Av.left {X Y : Type} [Fintype X] [Fintype Y] {f g : X → ℝ} (h : Av f g) :
    Av (fun w : X × Y => f w.1) (fun w => g w.1) := by
  unfold Av
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,←mul_sum]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

lemma Av.right {X Y : Type} [Fintype X] [Fintype Y] {f g : Y → ℝ} (h : Av f g) :
    Av (fun w : X × Y => f w.2) (fun w => g w.2) := by
  unfold Av
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact sum_le_sum fun _ _ => h

end Debye.Pins
namespace Debye.Grid.Trail
open Pins RealBox
variable {m n R i j a h v o : ℕ} {d z bK C : ℝ} {c : Site m}
    (X : Trail c n R a h) (Y : Trail c n R v o)
    (P : Vessel (Site m)) (p : Site m)

def old (i j : ℕ) (w : Token R × Token R) : Finset (Site m) :=
  X.track w.1 i ∪ Y.track w.2 j

lemma old_seen (hi : i≤R.sqrt) (hj : j≤R.sqrt)
    (w u : Token R × Token R) (hw : Past i w.1 u.1) (hu : Past j w.2 u.2) :
    X.old Y i j w = X.old Y i j u := by rw [old,old,X.past hi hw,Y.past hj hu]

lemma old_ne (h : 0 < i+j) (w : Token R × Token R) : (X.old Y i j w).Nonempty := by
  by_cases hi : 0 < i
  · exact (X.ne w.1 hi).mono subset_union_left
  exact (Y.ne w.2 (show 0 < j by omega)).mono subset_union_right

lemma arm_size (hR : 10000 ≤ R) (hi : i≤R.sqrt) : (2*i)^2 ≤ (R/20)^2 :=
  (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hi) 2).trans (Garden.sample_size hR)

theorem averaged_record (hd : 0 < d) (ha : 0 ≤ rowAct d z bK n)
    (hc : 0 ≤ C) (h : SLoss d z bK C) (hn : 16 ≤ n)
    (hR : m ≤ 49*R*n) (hB : P.B = box m d (rowAct d z bK n) 0 .N)
    (hi : i≤R.sqrt) (hj : j≤R.sqrt) :
    Av (fun w => (record P p n (X.old Y i j w)).meanSquare)
      (fun _ => total (Pool.postage d C) R i j) := by
  have hu := X.large
  by_cases ht : 0 < i+j
  · rcases le_total i j with hl|hl
    · have hp : 0<j := by omega
      have hh := Y.g.pool.bill_avg p hd ha hc h hn hu hp (arm_size hu hj) rfl hl le_rfl
      refine Av.trans (Av.point fun w => ?_) (Av.right (Av.left hh))
      exact record_le P p hd ha hc h hn hR hB Y.g.pool hp (hj.trans Y.capacity.le)
        w.2.1 _ fun s => (Y.mem _ hj s).trans subset_union_right
    · have hp : 0 < i := by omega
      have hh := X.g.pool.bill_avg p hd ha hc h hn hu hp (arm_size hu hi) rfl le_rfl hl
      refine Av.trans (Av.point fun w => ?_) (Av.left (Av.left hh))
      exact record_le P p hd ha hc h hn hR hB X.g.pool hp (hi.trans X.capacity.le)
        w.1.1 _ fun s => (X.mem _ hi s).trans subset_union_left
  have hi₀ : i=0 := by omega
  have hj₀ : j=0 := by omega
  subst i j
  apply Av.point
  intro w
  rw [old,X.zero,Y.zero,union_empty,record_zero]
  have := Pool.postage_pos hd hc
  unfold total
  positivity

theorem old_regional (hd : 0 < d) (ha : 0 ≤ rowAct d z bK n)
    (hc : 0 ≤ C) (h : SLoss d z bK C) (hn : 16 ≤ n)
    (hB : P.B = box m d (rowAct d z bK n) 0 .N)
    (hi : i≤R.sqrt) (hj : j≤R.sqrt) (ht : 0 < i+j) (w : Token R × Token R)
    (S : Finset (Site m)) (hS : S.card ≤ 81*n^2) :
    (∫ x,(∑ u∈S,wipe (X.old Y i j w) x u)^2 ∂(ground P.B (X.old Y i j w)).law) ≤
      Pool.localPrice d C * (n:ℝ)^4 := by
  rw [hB]
  by_cases hp : 0 < i
  · exact X.g.pool.old_trace hd ha hc h hn S _ hS _ ((X.mem w.1 hi ⟨0,hp⟩).trans subset_union_left)
  exact Y.g.pool.old_trace hd ha hc h hn S _ hS _ ((Y.mem w.2 hj ⟨0,by omega⟩).trans subset_union_right)

end Debye.Grid.Trail
