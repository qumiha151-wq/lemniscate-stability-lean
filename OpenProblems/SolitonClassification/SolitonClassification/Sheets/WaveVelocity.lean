import SolitonClassification.Sheets.PhaseConvergence

/-! # The actual tangent in coordinates aligned with the instantaneous stress -/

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

def align (p : Profile) (β : ℝ) := spin (-β)/p.D

theorem generator_ne (p : Profile) : p.D≠0 := by
  intro h
  have q := congrArg Complex.re h
  simp [Profile.D] at q
  exact p.ap.ne' q

theorem align_ne (p : Profile) (β : ℝ) : align p β≠0 :=
  div_ne_zero (norm_ne_zero_iff.mp (by rw [spin_unit];norm_num)) (generator_ne p)

variable {p : Profile} (g : p.slow.Chart)

theorem stress_read (a x : ℝ) :
    spin ((frameAt g a x).2)=spin (-a)*conj (p.slow.e 0)*p.slow.e (g.time x) := by
  rw [frameAt,Profile.exact_lift,sub_eq_add_neg _ a,spin_add,
    p.direction_sub (g.live 0) (g.live (g.time x))]
  have b : conj (p.slow.e 0)*p.slow.e 0=1 := by
    rw [mul_comm,Complex.mul_conj',peak_direction];simp
  linear_combination -spin (p.heading (g.time x)-p.heading 0)*spin (-a)*b

theorem tangent_read (a β x : ℝ) :
    align p β*(rigid p a*p.T (arclength g x))=
      spin ((frameAt g a x).2-β)*wave (p.slow.phaseAt x) := by
  have h : p.T (arclength g x)=p.slow.e (g.time x)*wave (p.slow.phaseAt x) :=
    p.slow.tangent_phase (g.live _) (g.position x).symm (g.velocity x).symm
  rw [h,sub_eq_add_neg _ β,spin_add,stress_read,rigid,align]
  have i := generator_ne p
  field_simp

theorem gain_speed (x : ℝ) :
    (p.slow.speed (g.time x))⁻¹=√(bodyAt g x).2*gain g x := by
  have u : p.lapse (g.time x)=1/√(p.slow.w (g.time x)) := by
    simp [Profile.lapse,Exponential.Orbit.speed,Exponential.Orbit.sign,Exponential.Orbit.s,p.circuit_w]
  rw [gain,u,bodyAt,←mul_assoc,mul_one_div,div_self (Real.sqrt_pos.mpr (g.live _)).ne',one_mul]

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.stress_read
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.tangent_read
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.gain_speed
