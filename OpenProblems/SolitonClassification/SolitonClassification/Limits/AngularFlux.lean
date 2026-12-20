import SolitonClassification.Limits.SignedAngleLimit

/-! # The uncentered integral for arbitrary supports with no assumption of symmetry -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Physical
open Exponential.Orbit
variable {p : Exponential.Circuit} (g : p.slow.Chart)

theorem square_shift  {u : ℝ} (h : p.SupportLap u) (ε : ℝ) : (arc g).argument ε u=spin (2*turn p u)*(arc g).argument ε 0 := by
  have a : (arc g).x u=(arc g).x 0 ∧ (arc g).y u=(arc g).y 0 ∧
      (arc g).w u=(arc g).w 0 := by
    have v := p.w_period h 0
    have b := p.along_period h 0
    have c := p.across_period h 0
    rw [zero_add] at v b c
    simp only [arc,X,Y,s,b,c,v,and_self]
  have e : (arc g).ψ 0=0 := by simp [arc,cumulative]
  have m := samples_return g h
  unfold Arc.sample at m
  rw [Arc.argument,Arc.argument,corrected,corrected,two_mul,spin_add,spin_turn g h,←spin_add,←two_mul,e,mul_zero,spin_zero,
    coreRe,coreRe,coreIm,coreIm,m f₁,m f₂,m g₁,m g₂,a.1,a.2.1,a.2.2]
  ring

def angularFactor (p : Exponential.Circuit) (u : ℝ) :=
  (p.H:ℂ)^2*(spin (2*turn p u)-1)

theorem integral_factor {u : ℝ} (j : p.SupportLap u) :
    (∫ t in (0:ℝ)..u, main g t)+(∫ t in (0:ℝ)..u, extra g t)=
      angularFactor p u*(arc g).argument p.H⁻¹ 0 := by
  have z := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => flux_d g t)
    (((main_cont g).add (extra_cont g)).intervalIntegrable (0:ℝ) u)
  rw [←intervalIntegral.integral_add ((main_cont g).intervalIntegrable _ _)
    ((extra_cont g).intervalIntegrable _ _)]
  apply z.trans
  rw [square_shift g j,angularFactor]
  ring

end Physical

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Physical.square_shift
#print axioms ClosedSimilarity.Limits.Selected.Physical.integral_factor
