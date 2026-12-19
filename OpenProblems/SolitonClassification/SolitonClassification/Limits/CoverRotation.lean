import SolitonClassification.Limits.CoverNumber

/-! # A change of initial point preserves total turn and a covering multiplies it -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem integral_multiple (p : Profile) (n : ℕ) :
    (∫ t in (0:ℝ)..n*p.c.period, p.c.k t)=n*p.rotation := by
  have h (t : ℝ) : cumulative p.c.k (t+p.c.period)=cumulative p.c.k t+p.rotation := by
    have v := p.c.periodic_k.intervalIntegral_add_eq t 0
    rw [zero_add,←cumulative_sub p.curvature_cont] at v
    exact sub_eq_iff_eq_add'.mp v
  have j := repeat_angle h n 0
  simpa only [cumulative,zero_add,intervalIntegral.integral_same] using j

theorem SameCurve.rotation {p q : Profile} (h : SameCurve q p)
    {d : ℕ} (e : p.c.period=d*q.c.period) : p.rotation=d*q.rotation := by
  obtain ⟨ρ,_,b,w⟩ := h
  have j := (q.c.periodic_k.nat_mul d).intervalIntegral_add_eq b 0
  rw [zero_add,add_comm b,integral_multiple] at j
  have i : p.c.k=(fun t => q.c.k (t+b)) := funext fun t => (w t).2.2.symm
  rw [Profile.rotation,i,e,intervalIntegral.integral_comp_add_right,zero_add,j]

theorem SameCurve.cover {p q : Profile} (h : SameCurve q p)
    {j : ℕ} {m : ℤ} (b : RealCycle q j m) :
    ∃ d : ℕ, 0<d ∧ p.c.period=d*q.c.period ∧ p.rotation=d*(m*(2*π)) := by
  obtain ⟨d,i,e⟩ := periodic_number p.c.period_pos q.c.period_pos h.period b.period b.first
  exact ⟨d,i,e,(h.rotation e).trans (congrArg ((d:ℝ)*·) b.angle)⟩

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.SameCurve.cover
