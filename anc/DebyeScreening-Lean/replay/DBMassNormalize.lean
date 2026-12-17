import DBMassScale
open Filter Real Topology
noncomputable section
namespace Debye.Mass
open Grid Cross

namespace Tune
/- A scalar rescaling.  s=48 B r, x=log s, n=s N q, q→1.
The four auxiliary scales are l=N x^4, h=K/l², T=x^(-9), η=x^(-35). -/
def base (s x:ℝ) := x^6/s^2
def bill (A C K s x:ℝ) := 18*(2*base s x+4*A)/K^2+18*C
def fee (A C K s x q:ℝ) :=
  extra (x^6*q^2)*(x⁻¹)^6 +
    (q^2*bill A C K s x + C*(π^2/2)*(s⁻¹)^2)/2
def rho (A C K I b s x q J:ℝ) :=
  fee A C K s x q/(b*J) + I/b*(x⁻¹)^6

def net (A C K s x q ρ:ℝ) :=
   extra (x^6*q^2) + (18/K^2)*q^2*(x^20/s)*s⁻¹
   + (9/K^2)*ρ*(x^20/s)
   + (9/K^2)*(1+A/9*(x⁻¹)^27)*ρ*(x^55/s)
   + (72*A/K^2)*q^2*(x⁻¹)^3
   + 9*C*q^2*(x⁻¹)^2 + (π^2*C/4)*base s x

variable {N r s x q A C I K b y ρ:ℝ}

lemma gross_eq (hN:0<N) (hK:0<K) :
    gross (s*N*q) (base s x*N⁻¹^2) (A/N^2) (K/N^2) (9*N^2/K^2) (C*N^2) =
      (s*N*q)^2*bill A C K s x := by
  unfold gross bill
  field_simp
  ring

lemma fee_eq (hN:0<N) (hK:0<K) (hs:0<s) (hx:0<x) (hq:0<q) :
    extra ((base s x*N⁻¹^2)*(s*N*q)^2) + (base s x*N⁻¹^2)/2 *
     (gross (s*N*q) (base s x*N⁻¹^2) (A/N^2) (K/N^2) (9*N^2/K^2) (C*N^2) +
        (s*N*q)^2*(π^2/2)*(C*N^2/(s*N*q)^2)) = x^6*fee A C K s x q := by
  rw [gross_eq hN hK, show (base s x*N⁻¹^2)*(s*N*q)^2=x^6*q^2 by
    unfold base;field_simp]
  unfold fee base
  field_simp

lemma cap_eq (hN:0<N) (hK:0<K) (hs:0<s) (hx:0<x) (hq:0<q)
    (hb:0<b) (hbr:b*r=s) (hy:1<y) :
    priceCap (s*N*q) (base s x*N⁻¹^2) (C*N^2) y (I*r)
      (gross (s*N*q) (base s x*N⁻¹^2) (A/N^2) (K/N^2) (9*N^2/K^2) (C*N^2))
       = (s*x^6)*rho A C K I b s x q (r*(y-1)) := by
  rw [priceCap, fee_eq hN hK hs hx hq]
  unfold rho
  have hr : 0<r := pos_of_mul_pos_right (hbr ▸ hs : 0<b*r) hb.le
  have hy' : 0<y-1 := sub_pos.mpr hy
  field_simp
  rw [←hbr]
  ring

set_option maxHeartbeats 800000 in
lemma net_eq (hN:0<N) (hK:0<K) (hs:0<s) (hx:0<x) (hq:0<q) :
  extra ((base s x*N⁻¹^2)*(s*N*q)^2) + (base s x*N⁻¹^2)/2 *
    (sharp (s*N*q) (base s x*N⁻¹^2) (A/N^2) (K/(N*x^4)^2) (9*(N*x^4)^2/K^2)
        ((N*x^4)^2/9) (C*N^2) ((x⁻¹)^35) ((x⁻¹)^9) (s*x^6*ρ) +
        (s*N*q)^2*(π^2/2)*(C*N^2/(s*N*q)^2)) = net A C K s x q ρ := by
  rw [show (base s x*N⁻¹^2)*(s*N*q)^2=x^6*q^2 by unfold base;field_simp]
  unfold net sharp base
  field_simp
  ring

lemma feasible_aux {d ε:ℝ} {B j M:ℕ}
    (hB:0<B) (hj:0<j) (hM:0<M) (hK:K=stiffness d) (hkp:0<K)
    (hs:s=48*((B*j:ℕ):ℝ)) (hx:x=log s)
    (hq:q=1+(s*M)⁻¹) (hy:1<nextZ d j) (hy':nextZ d j ≤4)
    (h1:1≤x) (h2:x^4/s≤1) (h3:base s x≤1) (h4:A/9*x⁻¹≤1/2)
    (he: net A C K s x q (rho A C K I (48*B) s x q ((j:ℝ)*(nextZ d j-1)))≤ε^2/4) :
    feasible d C A I ε B j M := by
  have hx' : 0<x := zero_lt_one.trans_le h1
  have hb : 0<(48:ℝ)*B := by positivity
  have hs' : 0<s := by rw [hs];positivity
  have hbr : (48:ℝ)*B*j=s := by rw [hs];push_cast;ring
  have hN : 0<(M:ℝ) := by positivity
  have hq' : 0<q := by rw [hq];positivity
  have hq1 : 1≤q := by rw [hq];exact le_add_of_nonneg_right (by positivity)
  have hn : (Cross.side (B*j*M):ℝ) = s*M*q := by
    rw [hq];unfold Cross.side;push_cast;field_simp;rw [←hbr];ring
  have ht : heat (B*j)=base s x := by rw [hx,hs];rfl
  unfold feasible
  rw [hn,ht,←hK]
  simp only [mesh]
  refine ⟨hy,hy',mul_le_of_le_one_left (by positivity) h3,
        M*x^4,K/(M*x^4)^2,9*(M*x^4)^2/K^2,(M*x^4)^2/9,(x⁻¹)^35,(x⁻¹)^9,
        by positivity,?_,by positivity,by field_simp,by positivity,?_,?_,
        by positivity,?_,?_,by positivity,?_,?_⟩
  · rw [mul_comm (M:ℝ)]
    exact (mul_le_mul_of_nonneg_right ((div_le_one hs').mp h2) hN.le).trans
      (le_mul_of_one_le_right (by positivity) hq1)
  · field_simp;exact le_rfl
  · field_simp
  · exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h1)
  · rw [show (x⁻¹)^9*((M*x^4)^2/9)*(A/(M:ℝ)^2)=A/9*x⁻¹ by field_simp]
    exact h4
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ h1) (by decide)
  · rw [cap_eq hN hkp hs' hx' hq' hb hbr hy, net_eq hN hkp hs' hx' hq']
    exact he

end Tune

end Debye.Mass

