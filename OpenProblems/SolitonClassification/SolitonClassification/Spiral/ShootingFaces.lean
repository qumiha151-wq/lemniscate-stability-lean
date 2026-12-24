import SolitonClassification.Spiral.CenterLaunch
import SolitonClassification.Ray.ConeForms
import SolitonClassification.Ray.RayWeights

/-! # Entering the scaled system with quantitative signs at both ends -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

def jet (x : PeriodicSupportProfile 1 b 0) (r : ℝ) : Jet :=
  ⟨x.k (r^3)/r, x.v (r^3)/r^2, F x (r^3)/r^3, G x (r^3)/r^3-1⟩

structure Box (L A q K : ℝ) : Prop where
  base : 1000 ≤ L
  height : 0 < q
  small : q ≤ 1/10^12
  cap : 0 < A
  factor : 0 < K
  tight : A*K ≤ q/10000
  cubic : A^2*(K^3*(L^3)) ≤ 1/4
  tube : ∀ {b c m : ℝ}, |b| ≤ m → |c| ≤ m → m*K < 1 →
    Near (launch b c) (L^3) (m*K)

theorem boxes (s : 1000≤L) (y : 0<q) (z : q≤1/10^12) :
    ∃ A K : ℝ, Box L A q K := by
  have l : 1≤L := by linarith
  obtain ⟨K,e,h⟩ := estimate (show 0≤L^3 by positivity)
  have v : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have k : Tendsto (fun t : ℝ => t*K) (𝓝[>] 0) (𝓝 0) := by simpa using v.mul_const K
  have d : Tendsto (fun t : ℝ => t^2*(K^3*L^3)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (v.pow 2).mul_const (K^3*L^3)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨A,a,i,j⟩ := (pos.and
    ((k.eventually_lt_const (show 0 < q/10000 by positivity)).and
      (d.eventually_lt_const (show (0:ℝ)<1/4 by norm_num)))).exists
  exact ⟨A,K,s,y,z,a,e,i.le,j.le,h⟩

namespace Box
variable (p : Box L A q K)
include p

theorem one : 1≤L := by linarith only [p.base]

theorem S : 1≤L^3 := one_le_pow₀ p.one

theorem close (m : |b| ≤ ε) (n : |c| ≤ ε) (r : ε ≤ A) :
    Near (launch b c) (L^3) (ε*K) :=
  p.tube m n (by linarith only [p.tight,p.small,mul_le_mul_of_nonneg_right r p.factor.le])

theorem side (o : |σ|=1) (c₁ : σ*c=ε) (a : 0 < ε) (r : ε ≤ A)
    (m : |b| *(L^3)^2 ≤ ε/4) : Side (launch b c) (L^3) ε (ε*K) σ := by
  have e : |c|=ε := by
    simpa only [abs_mul,o,one_mul,abs_of_pos a] using congrArg abs c₁
  have n : |b| ≤ ε :=
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (n:=2) p.S)).trans
      (m.trans (by linarith only [a]))
  have t := p.factor
  have l := p.one
  refine ⟨p.close n e.le r,(initial _ _).1,a,p.S,o,by rw [(initial _ _).2,c₁],
    by linarith only [p.tight,p.small,mul_le_mul_of_nonneg_right r t.le],?_,m⟩
  have d := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.le r 2)
    (show 0≤K^3*L^3 by positivity)).trans p.cubic
  linear_combination ε*d

end Box

end

/-! ## Quantitative input size and positive unstable component on each slope face -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}
open Ray.Jet

theorem enter_W (j : 1≤L) (p : Near x (L^3) m) : (jet x L).W ≤ 10*m^2 := by
  have e (y : ℝ) (v : |y|≤m) (i : ℕ) : (y/L^i)^2 ≤ m^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_div,abs_of_pos (by positivity : 0<L^i),div_le_iff₀ (by positivity)]
    exact v.trans (le_mul_of_one_le_right ((abs_nonneg _).trans v) (one_le_pow₀ j))
  have b : L^3 ∈ Icc (0:ℝ) (L^3) := ⟨by positivity,le_rfl⟩
  have u := e _ (p.k _ b) 1
  rw [pow_one] at u
  have g : G x (L^3)/L^3-1 = (G x (L^3)-L^3)/L^3 := by field_simp
  rw [W,Ray.Jet.split]
  simp only [jet,g]
  linarith only [u,e _ (p.v _ b) 2,e _ (p.f _ b) 3,e _ (p.g _ b) 3]

theorem Box.entry (p : Box L A q K) (u : |b| ≤ A) (v : |c| ≤ A) :
    (jet (launch b c) L).W ≤ q^2/10^6 := by
  apply (enter_W p.one (p.close u v le_rfl)).trans
  have a := p.cap
  have d := p.factor
  linarith only [pow_le_pow_left₀ (show 0≤A*K by positivity) p.tight 2,sq_nonneg q]

theorem aligned {z : Jet} (o : |σ|=1) (e : 0≤σ*z.a) (f : 0≤σ*z.b)
    (g : -(σ*z.b)/2 ≤ σ*z.c) : z.u^2/2 ≤ z.P := by
  have k : σ*z.u=σ*z.a+σ*z.b+σ*z.c := by unfold u; ring
  have y : 0 ≤ σ*z.u := by linarith only [e,f,g,k]
  have h {v t : ℝ} (v₁ : -t ≤ σ*v) (v₂ : σ*v ≤ t) : v^2 ≤ t^2 := by
    have w := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨v₁,v₂⟩) 2
    rwa [abs_mul,o,one_mul,sq_abs] at w
  have a : z.a^2 ≤ (σ*z.u)^2 := h (by linarith only [e,y]) (by linarith only [k,g,f])
  have b : z.b^2 ≤ (2*(σ*z.u))^2 := h (by linarith only [f,y]) (by linarith only [k,g,e])
  have c : z.c^2 ≤ (σ*z.u)^2 :=
    h (by linarith only [k,e,g]) (by linarith only [k,e,f])
  have s : (σ*z.u)^2=z.u^2 := by rw [← sq_abs (σ*z.u),abs_mul,o,one_mul,sq_abs]
  have j : z.Z ≤ 18*z.u^2 := by
    linarith only [z.ZE,z.split,a,b,c,s]
  unfold Ray.Jet.P Ray.Jet.A
  linarith only [j,sq_nonneg z.u]

end

/-! ## The two opposite launch faces have a uniform growing component -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

def floor (L A : ℝ) := (A/(4*L^2))^2/2

theorem Side.project (y : Side x (L^3) A m σ) (l : 1 ≤ L) :
    A/(4*L^2) ≤ σ*(jet x L).u ∧ floor L A ≤ (jet x L).P := by
  obtain ⟨k,v,f⟩ := y.launch ⟨by positivity,le_rfl⟩
  have p := y.positive
  have ka : 0≤σ*(jet x L).a := by
    change 0≤σ*(x.k (L^3)/L)
    rw [← mul_div_assoc]
    exact div_nonneg k (by positivity)
  have va : A/(2*L^2) ≤ σ*(jet x L).b := by
    change _ ≤ σ*(x.v (L^3)/L^2)
    rw [← mul_div_assoc,show A/(2*L^2)=A/2/L^2 by field_simp]
    exact div_le_div_of_nonneg_right v (by positivity)
  have v₀ : 0≤σ*(jet x L).b := (by positivity : 0≤A/(2*L^2)).trans va
  have b : |b| ≤ A/(4*L^2) := by
    rw [le_div_iff₀ (by positivity)]
    have n : L^2≤(L^3)^2 := by
      rw [←pow_mul]
      exact pow_le_pow_right₀ l (by decide)
    linarith only [mul_le_mul_of_nonneg_left n (abs_nonneg b),y.pitch]
  have fa : -(A/(4*L^2)) ≤ σ*(jet x L).c := by
    change _ ≤ σ*(F x (L^3)/L^3)
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    exact le_trans (by rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_right b
      (by positivity : 0≤L^3))) f
  have r : A/(2*L^2)=2*(A/(4*L^2)) := by field_simp; ring
  have d : A/(4*L^2) ≤ σ*(jet x L).u := by
    rw [Ray.Jet.u,mul_add,mul_add]
    linarith only [ka,va,fa,r]
  have j := aligned y.sign ka v₀ (by linarith only [va,fa,r])
  refine ⟨d,le_trans ?_ j⟩
  have w := pow_le_pow_left₀ (by positivity : 0≤A/(4*L^2)) d 2
  rw [←sq_abs (σ*_ : ℝ),abs_mul,y.sign,one_mul,sq_abs] at w
  exact div_le_div_of_nonneg_right w (by norm_num)

theorem Box.project (p : Box L A q K) (o : |σ|=1) (c₁ : σ*c=ε)
    (a : 0<ε) (r : ε ≤ A) (m : |b| *(L^3)^2 ≤ ε/4) :
    0<σ*(jet (launch b c) L).u ∧ floor L ε ≤ (jet (launch b c) L).P := by
  have u := p.one
  obtain ⟨g,h⟩ := (p.side o c₁ a r m).project u
  exact ⟨lt_of_lt_of_le (by positivity) g,h⟩

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.boxes
#print axioms ClosedSimilarity.Limits.Spiral.Box.close
#print axioms ClosedSimilarity.Limits.Spiral.Box.side
#print axioms ClosedSimilarity.Limits.Spiral.Box.entry
#print axioms ClosedSimilarity.Limits.Spiral.aligned
#print axioms ClosedSimilarity.Limits.Spiral.Side.project
#print axioms ClosedSimilarity.Limits.Spiral.Box.project
