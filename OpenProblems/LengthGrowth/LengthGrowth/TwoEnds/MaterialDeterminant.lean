import LengthGrowth.TwoEnds.MovingZeros
import LengthGrowth.TwoEnds.PlaneImmersion

/-! # Recover signed curvature from the determinant of the two coordinate derivatives -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace Neumann


variable {j : ℤ}

variable {X Y θ K P S V : ℝ → ℝ → ℝ}

theorem Material.speed_smooth (h : Material j X Y θ K P S V) (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (V t) := by
  obtain ⟨p,q,r,_⟩ := h.smooth t ht
  have e : V t = fun u => deriv (X t) u * cos (θ t u) + deriv (Y t) u * sin (θ t u) := by
    funext u
    obtain ⟨a,b⟩ := h.tangent t ht u
    rw [a.deriv,b.deriv]
    linear_combination -V t u * Real.cos_sq_add_sin_sq (θ t u)
  rw [e]
  exact ((contDiff_infty_iff_deriv.mp p).2.mul r.cos).add
    ((contDiff_infty_iff_deriv.mp q).2.mul r.sin)

theorem Material.signed (h : Material j X Y θ K P S V) (ht : 0 ≤ t) :
    signedK (X t) (Y t) = K t := by
  funext u
  have e : normSpeed (X t) (Y t) u = V t u := h.speed ht u
  have p : deriv (X t) = fun y => V t y * cos (θ t y) := funext fun y => (h.tangent t ht y).1.deriv
  have q : deriv (Y t) = fun y => V t y * sin (θ t y) := funext fun y => (h.tangent t ht y).2.deriv
  have d := ((h.speed_smooth ht).differentiable (by simp) u).hasDerivAt
  have a := (d.mul (h.curvature t ht u).cos).deriv
  have b := (d.mul (h.curvature t ht u).sin).deriv
  have v := h.immersed t ht u
  simp only [Pi.mul_def] at a b
  simp only [signedK,e,p,q,a,b]
  field_simp
  linear_combination K t u * V t u^2 * Real.cos_sq_add_sin_sq (θ t u)

end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Material.signed
