import SolitonClassification.Sheets.WaveVelocity

/-! # Exact derivative in a fixed stress direction with the similarity generator removed -/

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

variable {p : Profile} (g : p.slow.Chart)

def zoom (a d β : ℝ) (o : ℂ) (x : ℝ) :=
  p.H • (align p β*(drawn g a (windowTime p x+d)-o))

def weight (t : ℝ) := √2*√(bodyAt g t).2*gain g t

theorem magnified_d (a d β : ℝ) (o : ℂ) (x : ℝ) :
    HasDerivAt (zoom g a d β o) (weight g (windowTime p x+d) •
      (spin ((frameAt g a (windowTime p x+d)).2-β)*wave (p.slow.phaseAt (windowTime p x+d)))) x := by
  have h : HasDerivAt (fun t => windowTime p t+d) (p.H⁻¹*√2) x := by
    simpa only [one_mul] using! ((((hasDerivAt_id' x).mul_const (√2)).const_mul p.H⁻¹).add_const d)
  have j := (plane_velocity g a (windowTime p x+d)).scomp x h
  apply (((j.sub_const o).const_mul (align p β)).const_smul p.H).congr_deriv
  rw [mul_smul_comm,mul_smul_comm,tangent_read,smul_smul,smul_smul,gain_speed,weight]
  congr 1
  have l := p.Hp
  field_simp

theorem weight_positive (x : ℝ) : 0<weight g x := by
  rw [weight,mul_assoc,←gain_speed]
  exact mul_pos (by positivity) (inv_pos.mpr (g.increasing _))

theorem At.wave {d θ : ℝ} (v : At p d θ) (t : ℝ) :
    wave (p.slow.phaseAt (windowTime p t+d))=wave (t+(θ+crest)) := by
  have a := v mW (windowTime p t)
  have b := v vW (windowTime p t)
  simp only [at_m,at_v,rate_time,add_assoc] at a b
  rw [Limits.wave,Limits.wave,Motion.phaseAt,a,b]

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.magnified_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.weight_positive
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.At.wave
