import LengthGrowth.TwoEnds.GridBoundary
import LengthGrowth.ActualFlow.ModePrimitive

/-! # Classical moment equations with no high derivatives in the forcing -/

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

theorem Weak.Identity.strong (h : Weak.Identity u v) (c : Continuous u) (d : Continuous v)
    (ht : 0 < t) : HasDerivAt u (v t) t := by
  let b := t/2
  have p : 0 < b := half_pos ht
  have q : b < t := half_lt_self ht
  have e := intervalIntegral.integral_hasDerivAt_right (d.intervalIntegrable b t (μ := volume))
    (d.stronglyMeasurableAtFilter _ _) d.continuousAt
  apply (e.add_const (u b)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds q] with r hr
  obtain ⟨a,j⟩ := mode_primitive c
    (fun _ _ => d.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (fun φ m k v => (h φ m k v).2) b r p hr.le
  rw [← sub_eq_iff_eq_add,← a.integral_deriv_eq_sub,intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_of_le hr.le]
  exact integral_congr_ae (j.mono fun _ h => h.deriv)

open Grid
namespace System
variable (D : System a n R l m η C B)

def lowRate (x : Sources) (ξ : ℝ) :=
  D.right.P.reducedRate x (D.frame x) ξ + D.left.P.reducedRate x (D.frame x) ξ

theorem Evolution.rate_cont (e : D.Evolution x) (ξ : ℝ) : Continuous (D.lowRate x ξ) :=
  (Weak.avg_cont (D.right.decay_cont e.coupled.fixed.1 e.rate_plus (e.good D) ξ)).add
    (Weak.avg_cont (D.left.decay_cont e.coupled.fixed.1 e.rate_minus (e.good D) ξ))

theorem Evolution.cancellation (e : D.Evolution x) {ξ : ℝ} (v : sin ξ = 0) :
    D.cosineRate x ξ =ᵐ[half] D.lowRate x ξ := by
  filter_upwards [e.sections D] with t h
  obtain ⟨u,w,y,p,q,r,j⟩ := h
  obtain ⟨a,b,c,d⟩ := e.outer D t
  obtain ⟨f,g,k⟩ := D.center_grid x t
  have hp := D.right.boundary e.coupled.fixed.1 e.rate_plus (e.good D) j.plus ξ c
    (by rw [a,mul_one,v])
  have hn := D.left.boundary e.coupled.fixed.1 e.rate_minus (e.good D) j.minus ξ d
    (by rw [b,mul_zero,sin_zero])
  rw [cosineRate,lowRate,Pi.add_apply,Pi.add_apply,hp,hn,j.curvature,j.slope,j.second,j.third,
    sub_add_sub_comm,Green.center _ _ _ _ _ _ _ _ _ rfl rfl (f.trans g.symm) k,sub_zero]

theorem Evolution.differentiate (e : D.Evolution x) {ξ : ℝ} (v : sin ξ = 0) (ht : 0 < t) :
    HasDerivAt (D.cosine x ξ) (D.lowRate x ξ t) t := by
  obtain ⟨c,k⟩ := e.moments D ξ
  exact (k.replace EventuallyEq.rfl (e.cancellation D v).symm).strong c (e.rate_cont D ξ) ht

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.differentiate
