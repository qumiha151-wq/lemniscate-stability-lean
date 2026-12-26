import SolitonClassification.NearMinimum.WaveSecantBounds

/-! # The common-phase equations and uniform error coefficients -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral PhaseOrder
namespace Cubic

variable {x y x' y' d c C K : ℝ} {s r : State} {f g : State → ℝ}

namespace Control
open State
variable (C : ℝ)
open FrozenStress (psi remJ)

theorem cPsi : Control C (fun s => psi s.h s.v (-s.W) s.Y) := by
  have h := ch C
  have v := cv C
  have x := (cW C).neg
  have y := cY C
  exact (((h.pow 3).mul ((x.pow 2).sub ((y.pow 2).quot 2))).quot 6).sub
    ((((h.mul v).mul x).mul y).quot 2)

theorem cJump : Control C State.jump := by
  change Control C (fun s => (-psi s.h s.v (-s.W) s.Y+
    s.a*s.P*s.z^2*s.A^2*s.h)/s.A^2)
  exact ((cPsi C).neg.add ((cDrive C).mul (ch C))).div (cAP C 2)

theorem cRem : Control C (fun s => remJ s.h s.v (-s.W) s.Y s.p) := by
  have h := ch C
  have v := cv C
  have x := (cW C).neg
  have y := cY C
  have a := cu C
  exact ((cp C).mul h).mul
    (((a.neg.mul v).mul (((x.pow 2).quot 3).add ((y.pow 2).quot 12))).add
    (((((a.pow 2).quot 2).add (((const 3).mul (v.pow 2)).quot 4)).mul x).mul y))

theorem cNoise : Control C (fun s => noise s.h s.v (-s.W) s.Y
    (longitudinal s.h s.v (s.b/s.a)) (lateral s.h s.v (s.b/s.a)) s.p) := by
  have h := ch C
  have v := cv C
  have x := (cW C).neg
  have y := cY C
  have w := (cb C).div (caI C)
  have l := (cu C).add (w.mul v)
  have j := (w.mul (cu C)).sub v
  exact (((v.mul h).mul (cp C)).quot 2).sub
    ((((h.pow 3).mul ((((const 2).mul x).mul l).sub (y.mul j))).quot 6).sub
    (((h.mul v).mul ((l.mul y).add (x.mul j))).quot 2))

theorem cCost : Control C (fun s => s.cost 2) := by
  have h := (cRem C).add ((cDrive C).mul (cNoise C))
  have j (s : State) : s.v*(-s.W)+s.h^2/2*s.Y=s.p := by unfold p State.u;ring
  change Control C (fun s => remJ s.h s.v (-s.W) s.Y (s.v*(-s.W)+s.h^2/2*s.Y)+
    s.a*s.P*s.z^2*s.A^2*noise s.h s.v (-s.W) s.Y (longitudinal s.h s.v (s.b/s.a))
    (lateral s.h s.v (s.b/s.a)) (s.v*(-s.W)+s.h^2/2*s.Y))
  simp only [j]
  exact h

theorem cOffset : Control C State.offset :=
  ((cJ C).sub (((ci C).pow 2).mul (cJump C))).div (cAI C)

end Control
end Cubic

end

/-! ## Simultaneous control of all four error coefficients -/

section
open Spiral PhaseOrder
namespace Cubic

variable {x y x' y' d c C K : ℝ} {s r : State} {f g : State → ℝ}

namespace Control
open State
variable (C : ℝ)
theorem cTurn : Control C State.turn := ((((ch C).pow 3).quot 6).mul (cW C)).div (cmI C)
theorem cGain : Control C State.gain := (cSkew C).neg.mul (cG C)

theorem cMix : Control C State.mix :=
  ((((cv C).neg.mul (cW C)).mul ((ci C).pow 2)).mul (cGain C)).add
    (((cu C).mul (cOffset C)).mul (cG C))

theorem cDrift : Control C State.driftErr :=
  (((ci C).mul (cReal C)).mul (cu C)).add (((cz C).mul (cB C)).mul (cv C))

theorem cM : Control C State.dM :=
  ((((const (-(9/2))).mul (cp C)).mul (cv C)).mul (cG C)).sub ((const 3).mul (cm C))

theorem cWrate : Control C State.dW :=
  ((((((const (-3)).mul ((cz C).pow 2)).mul (cP C)).mul
    (((ca C).mul (cu C)).add ((cb C).mul (cv C)))).mul (cG C)).div (cAI C)).add
    (((((const 3).mul (cp C)).mul (cu C)).mul (cY C)).mul (cG C) |>.div (cmI C))

theorem cErrM : Control C State.errM :=
  ((const (-(9/2))).mul (cMix C)).mul (cv C)

theorem cErrW : Control C State.errW := by
  have h := ((cDrift C).mul (cG C)).add (((cu C).mul ((ci C).pow 2)).mul (cGain C))
  exact (((((const (-3)).mul ((cz C).pow 2)).mul (cP C)).mul h).div (cAI C)).add
    ((((((const 3).mul (cp C)).mul (cu C)).mul (cOffset C)).mul (cG C)).div (cmI C))

theorem cErrJ : Control C State.errJ := by
  have h := ((((const 3).mul (ck C)).mul ((cz C).pow 2)).mul (cP C)).mul (cB C)
  exact (((h.mul (cu C)).mul (ci C)).mul (cGain C)).add
    (((((const 3).mul (ci C)).mul (cCost C)).mul (cG C)).div (cAP C 5))

theorem cErrL : Control C State.errL := by
  have h := ((cWrate C).mul (cm C)).sub ((cW C).mul (cM C))
  have r : Control C (fun s => (s.m^2)⁻¹) := by
    simp only [←inv_pow]
    exact (cmI C).pow 2
  exact ((((const (-3)).mul (cMix C)).mul (cu C)).div (cmI C)).add
    (((ci C).pow 2).mul (((const 3).mul (cTurn C)).sub
      (((((ch C).pow 3).quot 6).mul h).div r)))

end Control
end Cubic

end

/-! ## The two drift coefficients and the exact normalized difference equations -/

section
open Spiral PhaseOrder
namespace Cubic

def diff (d : ℝ) (f g : ℝ → ℝ) (t : ℝ) := (g t-f t)/d
def weight (k σ t : ℝ) := 3*k^2*t*u σ t
def charge (k σ t : ℝ) := 3*k^3*t^2*u σ t

namespace Arc
variable {k σ t a b d : ℝ} {f g : Arc}

def source (g : Arc) (k σ t : ℝ) := weight k σ t/g.A t
def link (f g : Arc) (k σ t : ℝ) :=
  weight k σ t*f.P/(f.A t*g.A t*(f.A t^2+f.A t*g.A t+g.A t^2))

/-- The difference of the leading drifts has two nonnegative coefficients
once the sign of the change in P has been reversed. -/
theorem split (p : 0<f.A t) (q : 0<g.A t) (k σ d : ℝ) :
    -(weight k σ t*(g.P/g.A t)-weight k σ t*(f.P/f.A t))/d=
    f.link g k σ t*diff d f.m g.m t+g.source k σ t*((f.P-g.P)/d) := by
  have l : 0<f.A t^2+f.A t*g.A t+g.A t^2 := by positivity
  rw [link,source,diff,m,m]
  by_cases e : d=0
  · simp [e]
  field_simp
  ring

structure Joint (f g : Arc) (k σ t : ℝ) : Prop where
  left : f.Motion k σ t
  right : g.Motion k σ t

namespace Joint
variable (e : Joint f g k σ t)
include e

theorem mass (d : ℝ) :
    ∃ x, HasDerivAt (diff d f.m g.m) x t ∧
      t*x+3*diff d f.m g.m t-(9/2*slope σ t^2)*diff d f.W g.W t=
      t⁻¹*(((g.point k σ t).errM-(f.point k σ t).errM)/d) := by
  obtain ⟨_,j,h⟩ := e.left.dm_eq
  obtain ⟨_,l,q⟩ := e.right.dm_eq
  refine ⟨_,(l.sub j).div_const d,?_⟩
  unfold diff
  linear_combination (1/d)*q - (1/d)*h

theorem position (d : ℝ) :
    ∃ x, HasDerivAt (diff d f.W g.W) x t ∧
      x-f.link g k σ t*diff d f.m g.m t-g.source k σ t*((f.P-g.P)/d)=
      t⁻¹^2*(((g.point k σ t).errW-(f.point k σ t).errW)/d) := by
  obtain ⟨_,j,h⟩ := e.left.dw_eq
  obtain ⟨_,l,q⟩ := e.right.dw_eq
  refine ⟨_,(l.sub j).div_const d,?_⟩
  rw [sub_sub,←split e.left.amp e.right.amp]
  unfold weight
  linear_combination (1/d)*q - (1/d)*h

theorem transverse (d : ℝ) :
    ∃ x, HasDerivAt (diff d f.J g.J) x t ∧
      x-charge k σ t*((g.P*g.B-f.P*f.B)/d)=
      t⁻¹^2*(((g.point k σ t).errJ-(f.point k σ t).errJ)/d) := by
  obtain ⟨_,j,h⟩ := e.left.dj_eq
  obtain ⟨_,l,q⟩ := e.right.dj_eq
  refine ⟨_,(l.sub j).div_const d,?_⟩
  unfold charge
  linear_combination (1/d)*q - (1/d)*h

theorem angle (d : ℝ) :
    HasDerivAt (diff d (f.corr σ) (g.corr σ))
      (t⁻¹^2*(((g.point k σ t).errL-(f.point k σ t).errL)/d)) t := by
  apply ((e.right.correct.sub e.left.correct).div_const d).congr_deriv
  ring

end Joint
end Arc
end Cubic

end

/-! ## A uniform bound for all rates and endpoint corrections -/

section
open Spiral PhaseOrder
namespace Cubic

variable {x y x' y' d c C K : ℝ} {s r : State} {f g : State → ℝ}

/-- A single constant for the four error laws and the three endpoint
corrections. There is no dependence on the length of the phase window. -/
structure Errors (K d : ℝ) (s r : State) : Prop where
  errM : Size K d s.errM r.errM
  errW : Size K d s.errW r.errW
  errJ : Size K d s.errJ r.errJ
  errL : Size K d s.errL r.errL
  turn : Size K d s.turn r.turn
  jump : Size K d s.jump r.jump
  offset : Size K d s.offset r.offset

theorem uniform_errors (C : ℝ) :
    ∃ K>0, ∀ ⦃d s r⦄, Close C d s r → Errors K d s r := by
  obtain ⟨K0,h0⟩ := Control.cErrM C
  obtain ⟨K1,h1⟩ := Control.cErrW C
  obtain ⟨K2,h2⟩ := Control.cErrJ C
  obtain ⟨K3,h3⟩ := Control.cErrL C
  obtain ⟨K4,h4⟩ := Control.cTurn C
  obtain ⟨K5,h5⟩ := Control.cJump C
  obtain ⟨K6,h6⟩ := Control.cOffset C
  let K := max K0 (max K1 (max K2 (max K3 (max K4 (max K5 (max K6 (1)))))))
  refine ⟨K,by unfold K;positivity,?_⟩
  intro d s r h
  refine ⟨(h0 h).mono ?_,
    (h1 h).mono ?_,
    (h2 h).mono ?_,
    (h3 h).mono ?_,
    (h4 h).mono ?_,
    (h5 h).mono ?_,
    (h6 h).mono ?_⟩
  all_goals unfold K; simp

end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Control.cCost
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Control.cOffset
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Control.cErrM
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Control.cErrW
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Control.cErrJ
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Control.cErrL
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Arc.Joint.mass
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Arc.Joint.position
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Arc.Joint.transverse
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Arc.Joint.angle
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.uniform_errors
