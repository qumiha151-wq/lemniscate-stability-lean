import SolitonClassification.Sheets.CenterAngle

/-! # Split the exact horizontal speed into a quadratic part and a small remainder -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Series

variable {s : Series} {θ : ℝ} {a d β : ℕ → ℝ} {z : Frame}

def bend (s : Series) (a d β : ℕ → ℝ) (n : ℕ) (t : ℝ) :=
  s.speedAt d n t*cos (s.offset a d β n t)*dslope M 0 t^2

def tiltError (s : Series) (θ : ℝ) (a d β : ℕ → ℝ) (n : ℕ) (t : ℝ) :=
  s.speedAt d n t*atPhase vW θ*(s.H n*sin (s.offset a d β n t))*V t

theorem Located.quadratic (h : s.Located θ a d β z) (w : s.Focused a d β) :
    Tendsto (fun x => s.bend a d β x.1 x.2) (focus 0) (𝓝 (factor z)) ∧
    Tendsto (fun x => s.tiltError θ a d β x.1 x.2) (focus 0) (𝓝 0) := by
  have m := speed_limit h.sample h.state h.live 0
  have i := offset_limit h.sample h.state h.live h.aligned 0
  have d := (continuousAt_dslope_same.mpr (M_d 0).differentiableAt).tendsto
  have b : Tendsto (@Prod.snd ℕ ℝ) (focus 0) (𝓝 0) := tendsto_snd
  constructor
  · simpa only [dslope_same,(M_d 0).deriv,V_at_start,cos_zero,mul_one,one_pow] using!
      (m.mul ((continuous_cos.tendsto 0).comp i)).mul ((d.comp b).pow 2)
  · simpa only [mul_zero,zero_mul] using!
      (((m.mul_const (atPhase vW θ)).mul (h.angular_sine w)).mul ((V_c.tendsto 0).comp b))

theorem exact_speed (θ : ℝ) (s : Series) (a d β : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    s.speedAt d n t*alongSpeed (atPhase vW θ) (s.offset a d β n t) t=
      s.bend a d β n t*t^2+(s.H n)⁻¹*s.tiltError θ a d β n t := by
  have j := sub_smul_dslope M 0 t
  simp only [sub_zero,origin_data.1,smul_eq_mul] at j
  unfold bend alongSpeed tiltError
  rw [←j]
  have e : 0<s.H n := (s.p n).Hp
  field_simp

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Located.quadratic
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.exact_speed
