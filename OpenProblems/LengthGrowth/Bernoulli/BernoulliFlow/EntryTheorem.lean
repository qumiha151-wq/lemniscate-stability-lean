import BernoulliFlow.EntryOscillator

/-! # From the bending cap to a 0.299 curvature ball without elliptic Fourier series -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
namespace Entry

theorem estimate {θ k : ℝ → ℝ} (z : Aligned θ k) :
    rms (fun t => k t-K t) < 0.299 := by
  have h := r_tri (z.cg.fun_sub barK_c) delta_c
  rw [show (fun t => k t-barK t-delta t)=(fun t => k t-K t) by
    funext t;rw [delta];ring] at h
  linarith only [shifted z,approximation,h]

/-- A single phase works for the tangent-angle tube and both curvature bounds. -/
theorem angular {θ k : ℝ → ℝ} (h : ClosedAngle θ k)
    (cap : tau^2*rms k^2 ≤ 4*π^2+74) :
    ∃ a : ℝ, Aligned (fun t => θ (t+a)-av θ) (fun t => k (t+a)) ∧
      rms (fun t => k (t+a)-K t) < 0.299 := by
  obtain ⟨a,z⟩ := align h (usable cap)
  exact ⟨a,z,estimate z⟩

theorem rescale (p : ClosedUnitFrenetCurve) :
    tau^2*rms (Physical.k p)^2=p.period*Physical.bending p := by
  rw [rsq,av,Physical.energy,Physical.scale]
  field_simp [tp.ne']

theorem physical (p : ClosedUnitFrenetCurve)
    (zero : (∫ s in (0:ℝ)..p.period,p.positionCurvature s)=0)
    (cap : p.period*Physical.bending p ≤ 4*π^2+74) :
    ∃ a : ℝ,rms (fun t => Physical.k p (t+a)-K t) < 0.299 := by
  obtain ⟨a,_,j⟩ := angular (Physical.closed p zero) (by rwa [rescale])
  exact ⟨a,j⟩

end Entry

end BernoulliFlow

#print axioms BernoulliFlow.Entry.estimate
#print axioms BernoulliFlow.Entry.angular
#print axioms BernoulliFlow.Entry.rescale
#print axioms BernoulliFlow.Entry.physical
