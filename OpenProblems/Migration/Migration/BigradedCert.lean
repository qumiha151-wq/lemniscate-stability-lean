import Migration.BigradedLine

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- A single statement for trigonometric polynomials scaled by an
integer denominator. The support is [-k,k] in the physical angle
and [-m,m] in the Chebyshev phase. -/
def Cert (W k m : ℕ) (p : Pair) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ s t x : ℝ, Real.cos t = 1-2*s → Codes W t x k m k p (f s x:ℂ)

def admissible (w : ℕ) (p : Pair) := Lane.ok w (summaryPair (w+1) p)
def score (w : ℕ) (p : Pair) := Lane.total w (summaryPair (w+1) p)
def pad (W j k : ℕ) (p : Pair) := pairShift (j+W*k) p

namespace Cert
variable {W k m n l w : ℕ} {p q : Pair} {f g : ℝ → ℝ → ℝ}

theorem sum (a : Cert W k m p f) (b : Cert W k m q g) :
    Cert W k m (pairAdd p q) (fun s x => f s x + g s x) := by
  intro s t x h;rw [Complex.ofReal_add]
  exact (a s t x h).plus (b s t x h)

theorem diff (a : Cert W k m p f) (b : Cert W k m q g) :
    Cert W k m (pairAdd p (pairNeg q)) (fun s x => f s x - g s x) := by
  intro s t x h;rw [Complex.ofReal_sub]
  exact (a s t x h).sub (b s t x h)

theorem mul (a : Cert W k m p f) (b : Cert W n l q g) :
    Cert W (k+n) (m+l) (pairMul p q) (fun s x => f s x * g s x) := by
  intro s t x h;rw [Complex.ofReal_mul,Nat.cast_add,Nat.cast_add]
  exact (a s t x h).mul (b s t x h)

theorem scale (a : Cert W k m p f) (r : ℤ) :
    Cert W k m (pairScale r p) (fun s x => (r:ℝ)*f s x) :=
  fun s t x h => (a s t x h).scale_real r

theorem expand (a : Cert W k m p f) (u v : ℕ) :
    Cert W (k+2*u) (m+v) (pad W u v p) f := by
  intro s t x h
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add]
  exact ((a s t x h).shift u v).mono (by omega)

theorem align (a : Cert W k m p f) (u v : ℕ) (s : k+2*u = n) (t : m+v = l) :
    Cert W n l (pad W u v p) f := by rw [←s,←t];exact a.expand u v

theorem uniform (a : Cert W k m p f) (hk : k < W) (ok : admissible w p = true)
    {s : ℝ} (hs : s ∈ Icc 0 1) (x : ℝ) : |f s x| ≤ (score w p:ℝ) := by
  let t := Real.arccos (1-2*s)
  have e : Real.cos t = 1-2*s := Real.cos_arccos (by linarith only [hs.2]) (by linarith only [hs.1])
  have h := (a s t x e).value hk (w:=w) ok
  rwa [Complex.norm_real,Real.norm_eq_abs] at h

end Cert

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Cert.mul
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Cert.align
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.Bigraded.Cert.uniform
