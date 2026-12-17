import DBPinPlan
import DBWindInvoice
open Finset
noncomputable section
namespace Debye.Cross
open Grid
open Slits (rangeOf region in_region)
variable {n N R r L : ℕ} {η:ℝ} {D:Strip}

def SitesSafe (c:Site n) (N R:ℕ) :=
  13*R*N ≤ c.1.val ∧ c.1.val + 13*R*N < n ∧ 13*R*N ≤ c.2.val ∧ c.2.val + 13*R*N < n

def traceAt (c:Site n) (N R u:ℕ) (j:Fin R) :=
    univ.filter (fun i=> rangeOf c i=u*R*N+j.val*N)

private lemma pairRad (hN:0<N) (j k:Fin R) :
    4*(R*N) < 8*R*N+j.val*N ∧ 8*R*N+j.val*N < 11*R*N+k.val*N ∧
      11*R*N+k.val*N ≤ 12*(R*N) := by
  have ha := Nat.mul_le_mul_right N j.isLt.le
  have hb := Nat.mul_le_mul_right N k.isLt.le
  have hp := Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) j.isLt) hN
  simp only [mul_assoc]
  omega

theorem free_sites (hN:0<N) (hR:10000≤R) :
    SitesSafe (centerPin (R*N)) N R ∧ ∀ j k,
      FreeBand (R*N) (traceAt (centerPin (R*N)) N R 8 j)
       (traceAt (centerPin (R*N)) N R 11 k) := by
  have : 0 < R := by omega
  constructor
  · simp only [SitesSafe,centerPin,side,mul_assoc]
    omega
  intro j k
  have he (i:Site (side (R*N))) :
      rangeOf (centerPin (R*N)) i = meshRad false 1 (inner (R*N)) i := by
    simp [rangeOf,centerPin,meshRad,rotate,inner,Nat.dist]
    omega
  obtain ⟨h₁,h₂,h₃⟩ := pairRad hN j k
  refine ⟨_,_,h₁,h₂,by omega,?_,?_⟩ <;> simp only [traceAt,ringFence,fence,he]

private lemma axisSafe {x:ℕ} (hx:x∈Ico (21*(4*r)) (28*(4*r))) (hu:R ≤ r) :
    13*R*N ≤ x*N ∧ x*N+13*R*N < side (4*r*N) := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hx
  have h₃ := Nat.mul_le_mul_right N (show 13*R ≤ x by omega)
  have h₄ := Nat.mul_le_mul_right N (show x+13*R ≤ 48*(4*r) by omega)
  rw [add_mul,mul_assoc 48] at h₄
  exact ⟨h₃,Nat.lt_succ_of_le h₄⟩

private lemma site_at {a:Cell} (b:Bool) (h:a∈unitZone (4*r)) (hu:R≤r) (N:ℕ) :
    ∃ c:Site (side (4*r*N)), SitesSafe c N R ∧ ∀i,rangeOf c i=meshRad b N a i := by
  obtain ⟨hx,hy⟩ := mem_product.mp h
  obtain ⟨xl,xr⟩ := axisSafe (N:=N) hx hu
  obtain ⟨yl,yr⟩ := axisSafe (N:=N) hy hu
  let x : Fin (side (4*r*N)) := ⟨a.1*N,by omega⟩
  let y : Fin (side (4*r*N)) := ⟨a.2*N,by omega⟩
  cases b
  · refine ⟨(x,y),⟨xl,xr,yl,yr⟩,fun i=>?_⟩
    simp [rangeOf,x,y,meshRad,rotate,Nat.dist]
    omega
  · refine ⟨(y,x),⟨yl,yr,xl,xr⟩,fun i=>?_⟩
    simp [rangeOf,x,y,meshRad,rotate,Nat.dist]
    omega

theorem massive_sites (b:Bool) (hN:0<N) (hD:Eligible (unitZone (4*r)) η r L D)
    (hR:10000≤D.r/940) :
    ∃ a∈unitZone (4*r), D.Inside η a ∧ ∃ c:Site (side (4*r*N)),
      SitesSafe c N (D.r/940) ∧ (∀i,rangeOf c i=meshRad b N a i) ∧
      (∀i∈region c (13*(D.r/940)*N),70*meshRad b N a i≤D.r*N) ∧
      ∀ j k,AdmissibleBand _ b N a D (traceAt c N (D.r/940) 8 j)
       (traceAt c N (D.r/940) 11 k) := by
  obtain ⟨_,hu,a,ha,hi⟩ := hD
  let R := D.r/940
  have h₁ : 940*R ≤ D.r := by unfold R;omega
  have h₂ : D.r ≤ 1000*R := by unfold R;omega
  obtain ⟨c,hs,he⟩ := site_at b ha (show R ≤ r by omega) N
  refine ⟨a,ha,hi,c,hs,he,?_,?_⟩
  · intro i h
    rw [←he i]
    refine (Nat.mul_le_mul_left 70 (in_region.mp h)).trans ?_
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right N (show 70*(13*R)≤D.r by omega)
  intro j k
  obtain ⟨_,hs₁,hs₂⟩ := pairRad hN j k
  have hh := Nat.mul_le_mul_right N h₂
  have hu' := Nat.mul_le_mul_right N h₁
  rw [mul_assoc] at hh hu'
  change 11*R*N+k.val*N ≤ 12*(R*N) at hs₂
  refine ⟨8*R*N+j.val*N,11*R*N+k.val*N,⟨?_,hs₁,by omega⟩,?_,?_⟩
  · rw [mul_assoc 8]
    omega
  · simp only [traceAt,fence,he,R]
  · simp only [traceAt,fence,he,R]

end Debye.Cross

#print axioms Debye.Cross.free_sites
#print axioms Debye.Cross.massive_sites
