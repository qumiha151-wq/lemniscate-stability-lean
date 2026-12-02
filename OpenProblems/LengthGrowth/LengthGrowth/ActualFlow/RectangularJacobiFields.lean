import LengthGrowth.ActualFlow.RectangularRayleigh

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace LengthGrowth.ActualFlow.RectangularSpectrum

/-- Normal components of translation perpendicular to the period drift
and of dilation, in the canonical frame at an inflection. -/
def acrossNormal (k : ℝ → ℝ) (h s : ℝ) := k s ^ 2 / (2*h)
def dilationField (k X : ℝ → ℝ) (h s : ℝ) :=
  X s * (deriv k s / h) - k s / h * acrossNormal k h s

/-- The two Jacobi fields clamped at the marked inflection have this
Wronskian everywhere. X is the axial coordinate in unit arclength. -/
theorem clamped_field_determinant {k X : ℝ → ℝ} {h : ℝ} (hp : 0 < h)
    (sm : ContDiff ℝ ∞ k) (rect : ∀ s, forceResidual k s = 0)
    (origin : k 0 = 0) (slope : deriv k 0 = h)
    (dX : ∀ s, HasDerivAt X (acrossNormal k h s) s) (s : ℝ) :
    acrossNormal k h s * deriv (dilationField k X h) s -
      deriv (acrossNormal k h) s * dilationField k X h s = -k s * X s := by
  let n := fun x => deriv k x / h
  let u := acrossNormal k h
  have ck := (contDiff_infty_iff_deriv.mp sm).2
  have dk := (sm.differentiable (by simp) s).hasDerivAt
  have dn : HasDerivAt n (-k s*u s) s := by
    apply (((ck.differentiable (by simp) s).hasDerivAt).div_const h).congr_deriv
    have re := rect s
    dsimp [forceResidual] at re
    dsimp [u, acrossNormal]
    field_simp
    linarith
  have du : HasDerivAt u (k s*n s) s := by
    apply ((dk.pow 2).div_const (2*h)).congr_deriv
    dsimp [n]
    field_simp
  have unit : n s ^ 2 + u s ^ 2 = 1 := by
    have e := rectangular_stress_constant sm rect s
    simp only [stressSquare, origin, slope] at e
    dsimp [n,u,acrossNormal]
    field_simp
    nlinarith only [e]
  have dv := ((dX s).mul dn).sub ((dk.div_const h).mul du)
  rw [show deriv (dilationField k X h) s = _ from dv.deriv, du.deriv]
  change u s * _ - (k s*n s) * (X s*n s-k s/h*u s) = _
  change u s * (u s * n s + X s * (-k s*u s) -
    (n s*u s + k s/h*(k s*n s))) - _ = _
  linear_combination -(k s * X s) * unit

/-- The affine Frenet equations differentiate to the Jacobi equation of a
stationary rectangular wave. Constant terms include the dilation and rotation
fields. Exchanging (a,b) for (b,-a) supplies the equation for b as well. -/
theorem frame_field_jacobi {k p a b : ℝ → ℝ} (A B : ℝ)
    (dk : ∀ s, HasDerivAt k (p s) s) (dp : ∀ s, HasDerivAt p (-(k s)^3/2) s)
    (da : ∀ s, HasDerivAt a (A-k s*b s) s)
    (db : ∀ s, HasDerivAt b (B+k s*a s) s) (s : ℝ) :
    deriv (deriv (deriv (deriv a))) s +
      (5/2:ℝ)*(k s)^2*deriv (deriv a) s + 5*k s*p s*deriv a s +
      (3*(p s)^2-(k s)^4/2)*a s = 0 := by
  let a1 := fun t => A-k t*b t
  let b1 := fun t => B+k t*a t
  let a2 := fun t => -(p t*b t+k t*b1 t)
  let b2 := fun t => p t*a t+k t*a1 t
  let q := fun t => -(k t)^3/2
  let a3 := fun t => -(q t*b t+2*p t*b1 t+k t*b2 t)
  have da1 (t : ℝ) : HasDerivAt a1 (a2 t) t := by
    exact ((dk t).mul (db t)).const_sub A
  have db1 (t : ℝ) : HasDerivAt b1 (b2 t) t :=
    ((dk t).mul (da t)).const_add B
  have da2 (t : ℝ) : HasDerivAt a2 (a3 t) t := by
    apply ((((dp t).mul (db t)).add ((dk t).mul (db1 t))).neg).congr_deriv
    dsimp [a3,q,b1]
    ring
  have db2 (t : ℝ) : HasDerivAt b2 (q t*a t + 2*p t*a1 t+k t*a2 t) t := by
    apply (((dp t).mul (da t)).add ((dk t).mul (da1 t))).congr_deriv
    dsimp [q,a1]
    ring
  have dq := (((dk s).pow 3).neg.div_const 2)
  have da3 := ((((dq.mul (db s)).add (((dp s).const_mul 2).mul (db1 s))).add
    ((dk s).mul (db2 s))).neg)
  rw [show deriv a = a1 from funext fun t => (da t).deriv,
    show deriv a1 = a2 from funext fun t => (da1 t).deriv,
    show deriv a2 = a3 from funext fun t => (da2 t).deriv,
    show deriv a3 s = _ from da3.deriv]
  dsimp [a1,b1,a2,b2,q]
  ring

/-- Boundary traces of either component in the affine Frenet system at a
zero of curvature with positive slope. -/
theorem inflection_field_jets {k p a b : ℝ → ℝ} {s h A B : ℝ}
    (dk : ∀ t, HasDerivAt k (p t) t) (dp : ∀ t, HasDerivAt p (-(k t)^3/2) t)
    (da : ∀ t, HasDerivAt a (A-k t*b t) t)
    (db : ∀ t, HasDerivAt b (B+k t*a t) t) (hk : k s = 0) (hp : p s = h) :
    deriv a s = A ∧ deriv (deriv a) s = -h*b s ∧
      deriv (deriv (deriv a)) s = -2*h*B := by
  let d1 := fun t => A-k t*b t
  let e1 := fun t => B+k t*a t
  let d2 := fun t => -(p t*b t+k t*e1 t)
  have hd (t : ℝ) : HasDerivAt d1 (d2 t) t := ((dk t).mul (db t)).const_sub A
  have de := ((dk s).mul (da s)).const_add B
  have h2 := (((dp s).mul (db s)).add ((dk s).mul de)).neg
  rw [show deriv a = d1 from funext fun t => (da t).deriv,
      show deriv d1 = d2 from funext fun t => (hd t).deriv,
      show deriv d2 s = _ from h2.deriv]
  simp [d1,d2,e1,hk,hp]
  ring

end LengthGrowth.ActualFlow.RectangularSpectrum
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.clamped_field_determinant
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.frame_field_jacobi
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.inflection_field_jets
