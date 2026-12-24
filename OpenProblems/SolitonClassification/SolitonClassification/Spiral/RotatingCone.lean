import SolitonClassification.Spiral.ShootingFaces

/-! # Differential inequalities with quadratic rotation errors -/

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

open Ray.Jet
variable {δ : ℝ} {y : ℝ → Jet} {z : Jet}

structure Rates (b : ℝ) (y : ℝ → Jet) (r : ℝ) : Prop where
  da : HasDerivAt (fun t => (y t).a) (rate r * ((y r).b + (y r).e (slow r))) r
  db : HasDerivAt (fun t => (y t).b) (rate r * ((y r).c + (y r).f (slow r))) r
  dc : HasDerivAt (fun t => (y t).c) (rate r * ((y r).a + (y r).g (slow r) - b * slow r)) r
  dd : HasDerivAt (fun t => (y t).d) (rate r * (y r).h (slow r)) r

theorem jet_rates (x : PeriodicSupportProfile 1 b 0) {r : ℝ} (p : 0 < r) : Rates b (jet x) r := by
  have t := hasDerivAt_id' r
  have k : HasDerivAt (fun t : ℝ => t^3) (3*r^2) r := by simpa [Pi.pow_def] using t.pow 3
  constructor
  · convert ((x.dk _).comp r k).div t p.ne' using 1 <;> try rfl
    simp [jet,Ray.Jet.e,rate,slow]
    field_simp
    ring
  · convert ((bend x _).comp r k).div (t.pow 2) (by exact pow_ne_zero 2 p.ne') using 1 <;> try rfl
    simp [jet,Ray.Jet.f,rate,slow]
    field_simp
    ring
  · convert ((dF x _).comp r k).div k (pow_ne_zero 3 p.ne') using 1 <;> try rfl
    simp [jet,Ray.Jet.g,rate,slow]
    field_simp
    ring
  · convert (((dG x _).comp r k).div k (pow_ne_zero 3 p.ne')).sub_const 1 using 1 <;> try rfl
    simp [jet,Ray.Jet.h,rate,slow]
    field_simp
    ring

namespace Rates

variable (o : Rates b y r)
include o

theorem du : HasDerivAt (fun t => (y t).u)
    (rate r * ((y r).u + (y r).perturb (slow r) - b * slow r)) r := by
  convert (o.da.add o.db).add o.dc using 1 <;> try rfl
  unfold u perturb
  ring

theorem dA : HasDerivAt (fun t => (y t).A) (rate r * ((y r).growth (slow r) - 2*(y r).u * (b*slow r))) r := by
  convert o.du.pow 2 using 1 <;> try rfl
  simp [growth,A]
  ring

theorem dZ : HasDerivAt (fun t => (y t).Z) (rate r * ((y r).decay (slow r) - 2*(3*(y r).c-(y r).u) * (b*slow r))) r := by
  convert (((o.da.sub o.db).pow 2).add ((o.db.sub o.dc).pow 2)).add
    ((o.dc.sub o.da).pow 2) using 1 <;> try rfl
  simp [decay,Z,u]
  ring

theorem dD : HasDerivAt (fun t => (y t).d^2) (rate r * (y r).drift (slow r)) r := by
  convert o.dd.pow 2 using 1 <;> try rfl
  simp [drift]
  ring

end Rates

end

/-! ## Quadratic costs of rotation in the unstable and contracting directions -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray.Jet
variable {δ : ℝ} {y : ℝ → Jet} {z : Jet}

def up (z : Jet) (b δ : ℝ) := z.growth δ - 2*z.u*(b*δ)
def down (z : Jet) (b δ : ℝ) := z.decay δ - 2*(3*z.c-z.u)*(b*δ)
def reserve (z : Jet) (b δ : ℝ) := z.I - 100*b^2*δ
def ahead (z : Jet) (b δ : ℝ) := z.P - 256*(b*δ)^2
def behind (z : Jet) (b δ : ℝ) := z.J - 256*(b*δ)^2

section
variable (e : z.Local δ) (b : ℝ)
include e

theorem up_bound : 19*z.A/10 - z.E/10^6 - 10*(b*δ)^2 ≤ up z b δ := by
  unfold up
  linarith only [e.grow,show z.A = z.u^2 from rfl,sq_nonneg (z.u-10*(b*δ))]

theorem down_bound : down z b δ ≤ -19*z.Z/20 + z.E/10^6 + 40*(b*δ)^2 := by
  unfold down
  linarith only [e.damp,z.deviations.2.2,sq_nonneg (3*z.c-z.u+40*(b*δ))]

theorem reserve_bound : z.E/2 ≤ up z b δ - down z b δ - z.drift δ +
    100*b^2*(4*δ^2/3) := by
  linarith only [up_bound e b,down_bound e b,e.drag,z.A0,z.Z0,
    show z.E=z.A+z.Z from rfl,sq_nonneg (b*δ)]

theorem ahead_bound : 2*ahead z b δ/3 ≤ up z b δ - down z b δ/10000 +
    256*(b*δ)^2*(8*δ/3) := by
  unfold ahead Ray.Jet.P
  linarith only [up_bound e b,down_bound e b,z.A0,z.Z0,show z.E=z.A+z.Z from rfl,
    sq_nonneg (b*δ),mul_nonneg (sq_nonneg (b*δ)) e.slow0]

theorem behind_bound : down z b δ - up z b δ/10000 +
    256*(b*δ)^2*(8*δ/3) ≤ -(2*behind z b δ/3) := by
  unfold behind J
  linarith only [up_bound e b,down_bound e b,z.A0,z.Z0,show z.E=z.A+z.Z from rfl,
    sq_nonneg (b*δ),mul_le_mul_of_nonneg_left e.slow1 (sq_nonneg (b*δ))]

end

end

/-! ## Differentiation of the compensated quantities -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray.Jet
variable {δ : ℝ} {y : ℝ → Jet} {z : Jet}

theorem slow_deriv (p : 0<r) :
    HasDerivAt slow (-(rate r)*(4*slow r^2/3)) r := by
  apply ((hasDerivAt_const r (1:ℝ)).div ((hasDerivAt_id' r).pow 4) (pow_ne_zero 4 p.ne')).congr_deriv
  simp [slow,rate]
  field_simp

theorem cost_deriv (b : ℝ) (p : 0<r) :
    HasDerivAt (fun t => 256*(b*slow t)^2)
      (-(rate r)*(256*(b*slow r)^2*(8*slow r/3))) r := by
  apply ((((slow_deriv p).const_mul b).pow 2).const_mul 256).congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

namespace Rates
variable (o : Rates b y r)
include o

theorem dReserve (p : 0<r) :
    HasDerivAt (fun t => reserve (y t) b (slow t))
      (rate r * (up (y r) b (slow r) - down (y r) b (slow r) - (y r).drift (slow r)
        + 100*b^2*(4*slow r^2/3))) r := by
  apply (((o.dA.sub o.dZ).sub o.dD).sub ((slow_deriv p).const_mul (100*b^2))).congr_deriv
  unfold up down
  ring

theorem dAhead (p : 0<r) :
    HasDerivAt (fun t => ahead (y t) b (slow t))
      (rate r * (up (y r) b (slow r) - down (y r) b (slow r)/10000
        + 256*(b*slow r)^2*(8*slow r/3))) r := by
  apply ((o.dA.sub (o.dZ.div_const 10000)).sub (cost_deriv b p)).congr_deriv
  unfold up down
  ring

theorem dBehind (p : 0<r) :
    HasDerivAt (fun t => behind (y t) b (slow t))
      (rate r * (down (y r) b (slow r) - up (y r) b (slow r)/10000
        + 256*(b*slow r)^2*(8*slow r/3))) r := by
  apply ((o.dZ.sub (o.dA.div_const 10000)).sub (cost_deriv b p)).congr_deriv
  unfold up down
  ring

end Rates

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.jet_rates
#print axioms ClosedSimilarity.Limits.Spiral.Rates.dA
#print axioms ClosedSimilarity.Limits.Spiral.Rates.dZ
#print axioms ClosedSimilarity.Limits.Spiral.reserve_bound
#print axioms ClosedSimilarity.Limits.Spiral.ahead_bound
#print axioms ClosedSimilarity.Limits.Spiral.behind_bound
#print axioms ClosedSimilarity.Limits.Spiral.slow_deriv
#print axioms ClosedSimilarity.Limits.Spiral.Rates.dAhead
#print axioms ClosedSimilarity.Limits.Spiral.Rates.dBehind
