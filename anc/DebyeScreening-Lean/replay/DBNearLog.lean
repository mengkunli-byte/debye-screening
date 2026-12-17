import DBHardyCut
import DBLogCompare
import DBCloudShift
import DBWaveLocal
import DBShiftLift
open Finset MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
noncomputable section
namespace Debye.Grid
open Shell
variable {n m r L : ℕ} {d d' σ C:ℝ}

def greenBudget (C:ℝ) (v:Heights n) : ℝ :=
    C*(∑i,v i^2) -
        (1/(2*Real.pi))*∑ i,∑ j,v i * v j * Real.log (max 1 (sep (coord i) (coord j)))

def GreenGood (C:ℝ) : Prop :=
  0<C ∧ ∀ {n:ℕ} (f v:Heights n), (∀i,0<groundedEnds i → f i =0) →
    (∑i,v i)=0 → (∑i,v i * f i)^2 ≤ grad f * greenBudget C v

theorem exists_greenGood : ∃C:ℝ, GreenGood C := log_compare

def Buffer (p:Site n) (r:ℕ) :=
  ∀j:Site n, 0<groundedEnds j → r ≤ shellIdx p j

theorem GreenGood.sound (hg:GreenGood C) (p:Site n) (h:Buffer p 1)
    (v:Heights n) (hv:∑i,v i=0) : 0≤greenBudget C v := by
  let f : Heights n := fun i => if i=p then 1 else 0
  have hf : ∀i,0<groundedEnds i → f i = 0 := by
    intro i hi
    by_cases he:i=p
    · subst i; have hp := h p hi; simp [shellIdx,Nat.dist] at hp
    · simp [f,he]
  have hp : p.1.val+1 < n := by
    by_contra! he
    have h1 := h p (by
      have h2 : p.1.val+1 = n := by omega
      unfold groundedEnds; rw [ite_eq_left h2]; omega)
    simp [shellIdx,Nat.dist] at h1
  let t : Site n := (⟨_,hp⟩,p.2)
  have hm : (p,t)∈bonds n := (mem_bonds _).mpr (Or.inl ⟨rfl,rfl⟩)
  have hn : t≠p := by intro h; have := congrArg (fun a => a.1.val) h; simp [t] at this
  have hcost : 0<grad f :=
    lt_of_lt_of_le (show 0<diffCost f (p,t) by simp [diffCost,f,hn])
      (single_le_sum (f:=diffCost f) (fun _ _ => sq_nonneg _) hm)
  exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hg.2 f v hf hv)) hcost

theorem GreenGood.to_free (hg:GreenGood C) (hd:0<d) (hd':d<d') (hm:0<m) :
    ∃L:ℕ, m≤L ∧ ∀{n:ℕ} (b p:Site n), Buffer p L →
      ∀ v:Heights n, (∑i,v i)=0 → (∀j, m<shellIdx p j → v j=0) →
      (anchor b d).dualVar (RealBox.source v) ≤ 4*Real.pi*d' * greenBudget C v := by
  obtain ⟨L,hL⟩ := localized m hm (show 0<(d'-d)/d by exact div_pos (by linarith) hd)
  refine ⟨m+L,by omega,?_⟩
  intro n b p hp v hv hs
  have hv' := hg.sound p (fun i h => le_trans (show 1≤m+L by omega) (hp i h)) v hv
  have hdd : 0<d' := hd.trans hd'
  refine dual_from_primal (anchored b d hd) _ _ (by positivity) ?_
  intro x
  obtain ⟨r,hr,hr',hl⟩ := hL p x
  have hj (i:Site n) (hi:0<groundedEnds i) : localize p r x i=0 := by
    have h := hp i hi
    have ht : tent r (shellIdx p i) = 0 := by unfold tent; omega
    simp [localize,ht]
  have he : (∑ i,v i * localize p r x i) = (∑ i,v i*x i) := by
    calc
      _ = ∑ i, (v i*x i-v i*centreMean p r x) := by
        apply sum_congr rfl
        intro i _
        by_cases hi:shellIdx p i≤r
        · rw [localize_core (by omega) hi,mul_sub]
        · simp [hs i (by omega)]
      _ = _ := by rw [sum_sub_distrib,←sum_mul,hv,zero_mul,sub_zero]
  rw [RealBox.source_apply,←he,anchor_base]
  refine (hg.2 _ _ hj hv).trans ((mul_le_mul_of_nonneg_right hl hv').trans ?_)
  rw [mul_add]
  apply le_add_of_le_of_nonneg _ (by positivity)
  unfold stiffness
  exact le_of_eq (by field_simp; ring)

theorem wave_src (b:Site n) (hd : 0<d) (σ:ℝ) (v:Heights n) :
   RealBox.source v (waveCov b hd σ (RealBox.source v)) =
     (anchor b d).dualVar (RealBox.source v) + σ*(∑i,v i^2) := by
  rw [wave_value]
  congr 2
  apply sum_congr rfl
  intro i _
  simp [RealBox.source_apply,Pi.basisFun_apply,Pi.single_apply]

def logForm (d e:ℝ) (v:Heights n) :=
  ∑i,∑j, v i*v j*
     Recovery.logKernel (2*d) e 1 (Recovery.grid 1 n i) (Recovery.grid 1 n j)

lemma grid_sep (i j:Site n) :
    ‖Recovery.grid 1 _ i-Recovery.grid 1 _ j‖ = sep (coord i) (coord j) := by
  rw [EuclideanSpace.norm_eq]
  simp [sep,coord,Recovery.grid,Fin.sum_univ_two]

lemma rec_injective (n:ℕ) : Function.Injective (Recovery.grid 1 n) := by
  intro i j h
  have h0 := congrArg (fun x : Recovery.Plane => x 0) h
  have h1 := congrArg (fun x : Recovery.Plane => x 1) h
  simp [Recovery.grid] at h0 h1
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

lemma logForm_eq (v:Heights n) (d C σ:ℝ) :
    logForm d (4*Real.pi*d*C+σ) v =
      4*Real.pi*d * greenBudget C v + σ*(∑i,v i^2) := by
  let S i j := v i*v j*Real.log (max 1 (sep (coord i) (coord j)))
  have h (i j:Site n) : v i*v j*Recovery.logKernel (2*d) (4*Real.pi*d*C+σ) 1
      (Recovery.grid 1 _ i) (Recovery.grid 1 _ j) =
        -(2*d) * S i j + if i=j then (4*Real.pi*d*C+σ)*v i^2 else 0 := by
    rw [Recovery.logKernel, Recovery.distH,grid_sep,max_comm]
    simp only [(rec_injective n).eq_iff]
    dsimp [S]
    split
    · subst j; ring
    · ring
  unfold logForm
  simp only [h, sum_add_distrib,←mul_sum, sum_ite_eq, mem_univ,ite_true]
  change -(2*d) * (∑i, ∑j,S i j) + _ = _
  unfold greenBudget S
  field_simp
  ring

def Translated (T:Site m ↪ Site n) (p:Site n) :=
   ∀i, (T i).1.val = p.1.val+i.1.val ∧ (T i).2.val = p.2.val+i.2.val

lemma Translated.near {T:Site m ↪ Site n} {p:Site n} (h:Translated T p) (i:Site m) :
    shellIdx p (T i) ≤ m := by
  rw [shellIdx,(h i).1,(h i).2]
  unfold Nat.dist
  omega

lemma Translated.form {T:Site m ↪ Site n} {p:Site n} (h:Translated T p)
    (v:Heights m) : greenBudget C (Order.ext T v) = greenBudget C v := by
  rw [greenBudget,greenBudget,Order.ext_sq]
  congr 2
  simp_rw [mul_assoc,←mul_sum]
  rw [Order.ext_sum]
  apply sum_congr rfl
  intro i _
  rw [Order.ext_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  simp [sep,coord,(h i).1,(h i).2,(h j).1,(h j).2]

theorem log_ready (hd:0<d) (hd':d<d') (σ:ℝ) :
    ∃ e:ℝ, ∀m:ℕ,0<m →
    ∃ L:ℕ, m≤L ∧ ∀ {n:ℕ} (b p:Site n), Buffer p L →
        ∀ T: Site m ↪ Site n, Translated T p → ∀v:Heights m, (∑i,v i)=0 →
          (RealBox.source v) (waveCov b hd σ (RealBox.source (Order.ext T v)) ∘ T)
            ≤ logForm d' e v := by
  obtain ⟨C,hC⟩ := exists_greenGood
  refine ⟨4*Real.pi*d'*C+σ,?_⟩
  intro m hm
  obtain ⟨L,hml,hL⟩ := hC.to_free hd hd' hm
  refine ⟨L,hml,?_⟩
  intro n b p hp T ht v hv
  have hs : ∀ j, m<shellIdx p j → Order.ext T v j = 0 := by
    intro j hj
    apply Order.ext_out
    rintro ⟨i,rfl⟩
    exact (ht.near i).not_gt hj
  have hw := hL b p hp (Order.ext T v) ((Order.ext_total T v).trans hv) hs
  rw [RealBox.source_apply, logForm_eq]
  simp only [Function.comp_apply]
  rw [← Order.ext_sum, ←RealBox.source_apply,wave_src,Order.ext_sq]
  rw [ht.form] at hw
  exact add_le_add hw le_rfl

end Debye.Grid

