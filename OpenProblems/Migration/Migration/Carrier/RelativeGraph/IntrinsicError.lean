import Migration.Carrier.WaveFlow.PeriodicGraph

/-! # An intrinsic height equation relative to a moving graph -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace RelativeGraph

section
open WaveFlow
variable {a b c d p q r z k j i t x u v w e m : ℝ}

/- The unit tangent is (c,d), the unit normal is (-d,c), and k,j
are the signed curvature and its arclength derivative. The four graph
derivatives p,q,r,z are evaluated at the horizontal component of the arc. -/

def tilt (c d p : ℝ) := d-p*c
def weight (c d p : ℝ) := c+p*d
def bend (c d k p q : ℝ) := weight c d p * k - q*c^2
def third (c d k j p q r : ℝ) :=
  weight c d p * j - tilt c d p * k^2 + 3*q*c*d*k - r*c^3

/-- This horizontal flux removes the entire first-order correction on
a coincident graph, for both directions of traversal. -/
def gauge (p q : ℝ) := 4*p*q^2/(1+p^2)^2
def gaugeX (p q r : ℝ) :=
  4*(q^3+2*p*q*r)/(1+p^2)^2 - 16*p^2*q^3/(1+p^2)^3

def flux (c d k p q : ℝ) :=
  4*q*c*d*k - 3/2 * tilt c d p * k^2 - gauge p q*c

def source (c d k p q r z : ℝ) :=
  q*(d^2-3/2*c^2)*k^2 + 2*r*c^2*d*k - z*c^4 +
    gaugeX p q r*c^2 - gauge p q*d*k - Graph.speed p q r z

def transport (c d k j p q r : ℝ) :=
  weight c d p*j + tilt c d p*k^2/2 - q*c*d*k - r*c^3 + gauge p q*c

theorem split :
    transport c d k j p q r = third c d k j p q r - flux c d k p q := by
  unfold transport third flux
  ring

theorem unit_identity (h : c^2+d^2=1) :
    weight c d p ^ 2 + tilt c d p ^ 2 = 1+p^2 := by
  unfold weight tilt
  linear_combination (1+p^2)*h

end

/-! ## Intrinsic derivatives of relative slope and relative curvature -/

section
open WaveFlow
variable {a b c d p q r z k j i t x u v w e m : ℝ}
variable {C D K J P Q R : ℝ → ℝ}

/-- Data along one arclength slice of the immersed curve. -/
structure Along (C D K J P Q R : ℝ → ℝ) (i z x : ℝ) : Prop where
  c' : HasDerivAt C (-(K x)*D x) x
  d' : HasDerivAt D (K x*C x) x
  k' : HasDerivAt K (J x) x
  j' : HasDerivAt J i x
  p' : HasDerivAt P (Q x*C x) x
  q' : HasDerivAt Q (R x*C x) x
  r' : HasDerivAt R (z*C x) x
namespace Along
variable (h : Along C D K J P Q R i z x)
include h

theorem slope :
    HasDerivAt (fun s => tilt (C s) (D s) (P s))
      (bend (C x) (D x) (K x) (P x) (Q x)) x := by
  apply (h.d'.sub (h.p'.mul h.c')).congr_deriv
  simp only [bend,weight]
  ring

theorem normal : HasDerivAt (fun s => weight (C s) (D s) (P s))
    (-(K x)*tilt (C x) (D x) (P x)+Q x*C x*D x) x := by
  apply (h.c'.add (h.p'.mul h.d')).congr_deriv
  simp only [tilt]
  ring

theorem curvature :
    HasDerivAt (fun s => bend (C s) (D s) (K s) (P s) (Q s))
      (third (C x) (D x) (K x) (J x) (P x) (Q x) (R x)) x := by
  apply ((h.normal.mul h.k').sub (h.q'.mul (h.c'.pow 2))).congr_deriv
  simp only [third,Pi.pow_apply]
  ring

theorem correction :
    HasDerivAt (fun s => gauge (P s) (Q s)) (gaugeX (P x) (Q x) (R x)*C x) x := by
  have n : 0<1+P x^2 := by positivity
  apply (((h.p'.const_mul 4).mul (h.q'.pow 2)).div
    (((h.p'.pow 2).const_add 1).pow 2) (pow_ne_zero _ n.ne')).congr_deriv
  simp only [gaugeX,Pi.mul_apply,Pi.pow_apply]
  field_simp
  ring

end Along

end

/-! ## Cancellation of curvature derivatives in the height equation -/

section
open WaveFlow
variable {a b c d p q r z k j i t x u v w e m : ℝ}
variable {C D K J P Q R : ℝ → ℝ}
namespace Along
variable (h : Along C D K J P Q R i z x)
include h

theorem divergence :
    HasDerivAt (fun s => transport (C s) (D s) (K s) (J s) (P s) (Q s) (R s))
      (weight (C x) (D x) (P x) * (i+K x^3/2) +
        source (C x) (D x) (K x) (P x) (Q x) (R x) z +
        Graph.speed (P x) (Q x) (R x) z) x := by
  have a := (h.normal.mul h.j').add ((h.slope.mul (h.k'.pow 2)).div_const 2)
  have b := a.sub (((h.q'.mul h.c').mul h.d').mul h.k')
  apply ((b.sub (h.r'.mul (h.c'.pow 3))).add (h.correction.mul h.c')).congr_deriv
  simp only [source,bend,Pi.mul_apply,Pi.pow_apply]
  ring

/-- The tangential term drops out of the material derivative. No division by
the horizontal component of the tangent is involved. -/
theorem height_law {X Y : ℝ → ℝ} {V : ℝ → ℝ → ℝ}
    (a : HasDerivAt X ((i+K x^3/2)*D x + v*C x) t)
    (b : HasDerivAt Y (-(i+K x^3/2)*C x + v*D x) t)
    (d : HasDerivAt (fun u => V u (X u))
      (Graph.speed (P x) (Q x) (R x) z + P x*deriv X t) t) :
    HasDerivAt (fun u => Y u - V u (X u))
      (-deriv (fun s => third (C s) (D s) (K s) (J s) (P s) (Q s) (R s) -
          flux (C s) (D s) (K s) (P s) (Q s)) x +
        source (C x) (D x) (K x) (P x) (Q x) (R x) z +
        v * tilt (C x) (D x) (P x)) t := by
  have j := h.divergence
  simp only [split] at j
  apply (b.sub d).congr_deriv
  rw [a.deriv,j.deriv,weight,tilt]
  ring

end Along

end

/-! ## Orientation-free factorizations of the geometric errors -/

section
open WaveFlow
variable {a b c d p q r z k j i t x u v w e m : ℝ}

def flat (p : ℝ) := (1+p^2)⁻¹
def tangentError (c p : ℝ) := c^2-flat p
def mixedError (d k p q : ℝ) := d*k-p*q*flat p^2
def squareError (k p q : ℝ) := k^2-q^2*flat p^3

theorem tangent_factor (l : c^2+d^2=1) :
    tangentError c p = -(d+p*c)*tilt c d p*flat p := by
  unfold tangentError tilt flat
  field_simp
  linear_combination l

theorem mixed_factor :
    mixedError d k p q = flat p *
      (tilt c d p * k + p*bend c d k p q + p*q*tangentError c p) := by
  unfold mixedError tangentError tilt bend weight flat
  field_simp
  ring

theorem square_factor (l : c^2+d^2=1) :
    squareError k p q = flat p * ((tilt c d p)^2*k^2 +
      bend c d k p q*(weight c d p*k+q*c^2) + q^2*tangentError c p*(c^2+flat p)) := by
  have n : flat p * (1+p^2) = 1 := inv_mul_cancel₀ (by positivity)
  unfold squareError bend tangentError
  linear_combination -flat p*k^2*(unit_identity (p:=p) l) - k^2*n

theorem flux_factor :
    flux c d k p q = 4*q*c*mixedError d k p q - 3/2*tilt c d p*k^2 := by
  unfold flux gauge mixedError flat
  field_simp
  ring

end

/-! ## The graph speed is exactly the reference part of the vertical source -/

section
open WaveFlow
variable {a b c d p q r z k j i t x u v w e m : ℝ}

theorem graph_match (p q r z : ℝ) :
    q*(1-5/2*flat p)*(q^2*flat p^3) +
      (2*r*flat p-gauge p q)*(p*q*flat p^2) - z*flat p^2 +
        gaugeX p q r*flat p = Graph.speed p q r z := by
  unfold Graph.speed flat gauge gaugeX
  field_simp
  ring

theorem source_factor (l : c^2+d^2=1) :
    source c d k p q r z =
      q*(1-5/2*c^2)*squareError k p q +
      (2*r*c^2-gauge p q)*mixedError d k p q +
      tangentError c p*(2*r*p*q*flat p^2-z*(c^2+flat p) + gaugeX p q r -
        5/2*q^3*flat p^3) := by
  unfold source squareError mixedError tangentError
  rw [←graph_match]
  linear_combination q*k^2*l

theorem coincidence (l : c^2+d^2=1) (a : tilt c d p=0) (b : bend c d k p q=0) :
    flux c d k p q = 0 ∧ source c d k p q r z = 0 := by
  rw [flux_factor,source_factor l,mixed_factor (c:=c),square_factor l,
    tangent_factor l,a,b]
  simp

end

end RelativeGraph

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.RelativeGraph.split
#print axioms MigrationGeometry.Carrier.RelativeGraph.unit_identity
#print axioms MigrationGeometry.Carrier.RelativeGraph.Along.slope
#print axioms MigrationGeometry.Carrier.RelativeGraph.Along.normal
#print axioms MigrationGeometry.Carrier.RelativeGraph.Along.curvature
#print axioms MigrationGeometry.Carrier.RelativeGraph.Along.correction
#print axioms MigrationGeometry.Carrier.RelativeGraph.Along.divergence
#print axioms MigrationGeometry.Carrier.RelativeGraph.Along.height_law
#print axioms MigrationGeometry.Carrier.RelativeGraph.tangent_factor
#print axioms MigrationGeometry.Carrier.RelativeGraph.mixed_factor
#print axioms MigrationGeometry.Carrier.RelativeGraph.square_factor
#print axioms MigrationGeometry.Carrier.RelativeGraph.flux_factor
#print axioms MigrationGeometry.Carrier.RelativeGraph.graph_match
#print axioms MigrationGeometry.Carrier.RelativeGraph.source_factor
#print axioms MigrationGeometry.Carrier.RelativeGraph.coincidence
