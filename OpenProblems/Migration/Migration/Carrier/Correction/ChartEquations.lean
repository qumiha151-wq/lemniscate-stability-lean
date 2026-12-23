import Migration.Carrier.Correction.BackgroundSystem

/-! # The shifted correction system and the original chart laws on the closed past -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Correction

section
open SlowHeat SlowHeat.Parameters EvenHeat EvenHeat.Background
variable {t q : ℝ}

abbrev Path := ℝ → ℝ → Step

def shiftedMass (A : Setup) (v : Path) (t q : ℝ) :=
  (A.input t q).linear (v t q) + (A.input t q).excess (v t q)

/-- System (3.3) with the data (4.15)-(4.17) and the continuous divided field. -/
structure Solves (A : Setup) (v : Path) : Prop where
  scalar : ∀ t≤0, ∀ q, (v t q).A = (v t 0).A
  quotient : ∀ t≤0, ∀ q, (v t q).B - (v t q).A = sin q*(v t q).r
  slope : ∀ t≤0, ∀ q, HasDerivAt (fun y => (v t y).Y) (v t q).Yq q
  bend : ∀ t≤0, ∀ q, HasDerivAt (fun y => (v t y).Yq) (v t q).Yqq q
  height : ∀ t≤0, ∀ q, let x := A.input t q
    HasDerivWithinAt (fun u => (v u q).Y)
      (2*x.d*(v t q).r + x.G (v t q) - (v t q).Yqq - 3/2*(v t q).Y) (Iic 0) t
  middle : ∀ t≤0, ∀ q, let x := A.input t q
    HasDerivAt (fun y => sin y^2*((v t y).B-(v t y).A))
      (sin q^2/x.M*((v t q).U+x.J (v t q))) q
  current : ∀ t≤0, Differentiable ℝ (fun q => (v t q).U)
  mass : ∀ t≤0, ∀ q, HasDerivWithinAt (fun u => shiftedMass A v u q)
    (deriv (fun y => (v t y).U) q - shiftedMass A v t q/2) (Iic 0) t

def scale (t : ℝ) := Real.exp (t/2)
theorem scale_t (t : ℝ) : HasDerivAt scale (scale t/2) t := by
  apply (((hasDerivAt_id' t).div_const 2).exp).congr_deriv
  unfold scale
  ring

theorem scale_pos (t : ℝ) : 0<scale t := exp_pos _

structure Fields where
  y : ℝ → ℝ → ℝ
  z : ℝ → ℝ → ℝ
  zq : ℝ → ℝ → ℝ
  b : ℝ → ℝ → ℝ
  a : ℝ → ℝ
  r : ℝ → ℝ → ℝ
  I : ℝ → ℝ → ℝ

namespace Fields
variable (X : Fields)

def D (t q : ℝ) := Real.sqrt (1+2*X.b t q)
def m (t q : ℝ) := X.D t q * (sin q^2 + X.z t q^2)
def force (t q : ℝ) :=
  2*X.r t q*cos q*X.z t q - 2*X.b t q*X.zq t q - 2*X.a t*X.y t q
def f (t q : ℝ) := sin q^2*(X.b t q - X.a t)

/-- Differential identities of (2.1) in the chart, with the quotient retained at the turns. -/
structure Laws : Prop where
  trace : ∀ t≤0, X.a t = X.b t 0
  ratio : ∀ t≤0, ∀ q, X.b t q-X.a t = sin q*X.r t q
  slope : ∀ t≤0, ∀ q, HasDerivAt (X.y t) (X.z t q) q
  bend : ∀ t≤0, ∀ q, HasDerivAt (X.z t) (X.zq t q) q
  height : ∀ t≤0, ∀ q,
    HasDerivWithinAt (fun u => X.y u q) (X.force t q-X.zq t q-X.y t q) (Iic 0) t
  middle : ∀ t≤0, ∀ q, HasDerivAt (X.f t) (sin q^2 / X.m t q * X.I t q) q
  current : ∀ t≤0, Differentiable ℝ (X.I t)
  mass : ∀ t≤0, ∀ q,
    HasDerivWithinAt (fun u => X.m u q) (deriv (X.I t) q) (Iic 0) t

end Fields

def total (A : Setup) (v : Path) : Fields where
  y t q := (A.input t q).height (v t q)
  z t q := (A.input t q).slope (v t q)
  zq t q := (A.input t q).bend (v t q)
  b t q := (A.input t q).strain (v t q)
  a t := scale t * (v t 0).A
  r t q := (A.input t q).quotient (v t q)
  I t q := (A.input t q).flux (v t q)

end

end Correction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Correction.scale_t
