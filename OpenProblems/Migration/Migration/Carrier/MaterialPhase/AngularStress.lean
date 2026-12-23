import Migration.Carrier.MaterialPhase.TurnRegularity
import Migration.Carrier.ClosedTrack

/-! # Vector stress and the reciprocal tangent formula for the material phase rate -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MaterialPhase

section
open Correction SlowHeat
variable {X : Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}

namespace Chart
def pos (X : Fields) (t : ℝ) := oval (X.y t)
def tangent (X : Fields) (t q : ℝ) := -(sin q:ℂ) + ↑(X.z t q) * Complex.I
def second (X : Fields) (t q : ℝ) := -(cos q:ℂ) + ↑(X.zq t q) * Complex.I
def velocity (X : Fields) (t q : ℝ) :=
  ((X.force t q - X.zq t q - X.y t q : ℝ) : ℂ)*Complex.I
def dilation (X : Fields) (t : ℝ) := 1+2*X.a t
def stress (X : Fields) (t q : ℝ) := (X.D t q:ℂ) * tangent X t q
def stressQ (X : Fields) (t q : ℝ) :=
  ((bq X t q/X.D t q : ℝ):ℂ) * tangent X t q + (X.D t q:ℂ) * second X t q

theorem norm_tangent (X : Fields) (t q : ℝ) :
    ‖tangent X t q‖^2 = sin q^2 + (X.z t q)^2 := by
  rw [Complex.sq_norm]
  simp [tangent,Complex.normSq_apply,-Complex.ofReal_sin,pow_two]

theorem m_eq (X : Fields) (t q : ℝ) : X.m t q = X.D t q * ‖tangent X t q‖^2 := by
  rw [norm_tangent]
  rfl

namespace Sound
variable (h : Sound X)
include h

theorem tangent_ne (u : t≤0) (q : ℝ) : tangent X t q ≠ 0 := by
  have d := h.m_pos u q
  intro e
  simp [m_eq,e] at d

theorem pos_q (u : t≤0) (q : ℝ) : HasDerivAt (pos X t) (tangent X t q) q := by
  have z := (hasDerivAt_cos q).ofReal_comp.add
    ((h.laws.slope t u q).ofReal_comp.mul_const Complex.I)
  rw [Complex.ofReal_neg] at z
  exact z

theorem tan_q (u : t≤0) (q : ℝ) : HasDerivAt (tangent X t) (second X t q) q :=
  (hasDerivAt_sin q).ofReal_comp.neg.add ((h.laws.bend t u q).ofReal_comp.mul_const Complex.I)

theorem pos_t (u : t≤0) (q : ℝ) :
    HasDerivWithinAt (fun v => pos X v q) (velocity X t q) (Iic 0) t :=
  (((h.laws.height t u q).ofReal_comp.mul_const Complex.I).const_add (cos q:ℂ))

theorem stress_q (u : t≤0) (q : ℝ) : HasDerivAt (stress X t) (stressQ X t q) q :=
  (h.metric_q u q).ofReal_comp.mul (h.tan_q u q)

end Sound
end Chart

end

/-! ## The two component equations are one vector stress law at every angle -/

section
open Correction SlowHeat
variable {X : Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
namespace Chart
namespace Sound
variable (h : Sound X)
include h

theorem stress_force (u : t≤0) (q : ℝ) :
    (X.D t q:ℂ) * stressQ X t q =
      (bq X t q:ℂ)*tangent X t q + ((1+2*X.b t q:ℝ):ℂ)*second X t q := by
  rw [stressQ,←h.metric_sq u q,mul_add,←mul_assoc,←mul_assoc,
    ←Complex.ofReal_mul,←Complex.ofReal_mul,mul_div_cancel₀ _ (h.D_pos u q).ne',pow_two]

theorem components (u : t≤0) (q : ℝ) :
    velocity X t q + (dilation X t:ℂ)*pos X t q - (β X t q:ℂ)*tangent X t q =
      -(bq X t q:ℂ)*tangent X t q - ((1+2*X.b t q:ℝ):ℂ)*second X t q := by
  have y := h.laws.ratio t u q
  apply Complex.ext
  · simp [velocity,dilation,pos,oval,tangent,second,bq,
      -Complex.ofReal_sin,-Complex.ofReal_cos]
    linear_combination -2*cos q*y
  · simp [velocity,dilation,pos,oval,tangent,second,bq,Fields.force,
      -Complex.ofReal_sin,-Complex.ofReal_cos]
    ring

theorem vector_law (u : t≤0) (q : ℝ) :
    velocity X t q + (dilation X t:ℂ)*pos X t q - (β X t q:ℂ)*tangent X t q =
      -(X.D t q:ℂ)*stressQ X t q := by
  rw [h.components u q,neg_mul (X.D t q:ℂ),h.stress_force u q]
  ring

theorem α_lower (u : t≤0) : 1/2 < dilation X t := (h.valid.2 t u).1

theorem regular (u : t≤0) (q : ℝ) : deriv (pos X t) q ≠ 0 := by
  rw [(h.pos_q u q).deriv]
  exact h.tangent_ne u q

end Sound
end Chart

end

/-! ## The material phase rate from the derivative of the reciprocal tangent -/

section
open Correction SlowHeat
variable {X : Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open Modulation

/-- Reciprocal conjugation is an involution even under the totalized inverse convention. -/
def dual (z : ℂ) := (conj z)⁻¹

theorem dual_dual (z : ℂ) : dual (dual z) = z := by simp [dual]
theorem dual_ne {z : ℂ} (p : z≠0) : dual z≠0 := by simpa [dual]

theorem dual_deriv {U : ℝ → ℂ} {d : ℂ} (h : HasDerivAt U d x) (p : U x≠0) :
    HasDerivAt (dual ∘ U) (-(conj d)/(conj (U x))^2) x := by
  have g : HasDerivAt (fun y => conj (U y)) (conj d) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x h
  exact g.inv (by simpa)

theorem rate_dual {z : ℂ} (h : z≠0) (d : ℂ) :
    phaseRate (dual z) (-(conj d)/(conj z)^2) = -(conj z * z) * d := by
  simp only [phaseRate,dual,map_neg,map_div₀,map_pow,map_inv₀,starRingEnd_self_apply]
  have g : conj z≠0 := by simpa
  field_simp

theorem stress_rate {z : ℝ → ℂ} (p : z x≠0) {d : ℂ}
    (h : HasDerivAt (dual ∘ z) d x) :
    phaseRate (z x) (deriv z x) = -(conj (dual (z x))*dual (z x)) * d := by
  have e := dual_deriv h (dual_ne p)
  have a : dual ∘ (dual ∘ z) = z := funext fun t => dual_dual _
  rw [a] at e
  rw [e.deriv]
  exact (congrArg (fun a => phaseRate a (-(conj d)/(conj (dual (z x)))^2))
    (dual_dual (z x)).symm).trans (rate_dual (dual_ne p) d)

end

end MaterialPhase

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MaterialPhase.Chart.Sound.pos_q
#print axioms MigrationGeometry.Carrier.MaterialPhase.Chart.Sound.pos_t
#print axioms MigrationGeometry.Carrier.MaterialPhase.Chart.Sound.stress_q
#print axioms MigrationGeometry.Carrier.MaterialPhase.Chart.Sound.vector_law
#print axioms MigrationGeometry.Carrier.MaterialPhase.stress_rate
