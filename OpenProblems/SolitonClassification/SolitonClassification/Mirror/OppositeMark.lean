import SolitonClassification.Mirror.HalfClock

/-! # The diametrically opposite parameter value is again a normal mark -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

theorem normal_vertical {p : Profile} {x : ℝ} (m : MirrorPoint p.X (p.arcAt x)) :
    p.slow.v x=0 ∧ p.along x=0 := by
  obtain ⟨b,v,n⟩ := (normal_iff p _).mp m
  have i : p.slow.v x=0 := by
    change p.c.v (p.arcAt x)/p.A^2/p.slow.w x=0
    rw [v,zero_div,zero_div]
  have y : p.tangential x=0 := by
    change (p.a*p.c.tangentSupport _-p.b*p.c.normalSupport _)/p.A=0
    rw [n,b,mul_zero,zero_mul,sub_zero,zero_div]
  exact ⟨i,by rw [Profile.along,y,i,mul_zero,zero_mul,sub_zero]⟩

theorem half_location (p : Profile) (x : ℝ) :
    p.arcAt (x+p.length/2)=p.arcAt x+p.c.period/2 := by
  rw [p.arc_shift,←mul_div_assoc,Profile.length,mul_div_cancel₀ _ p.Ap.ne']

theorem Origin.opposite {p : Profile} {x : ℝ} (o : Origin p x) :
    MirrorPoint p.X (p.arcAt (x+p.length/2)) := by
  rw [half_location,mirror_period o.mirror,show
    2*(p.arcAt x+p.c.period/2-p.arcAt x)=p.c.period by ring]
  exact p.c.periodic_k

theorem Origin.hit {p : Profile} {x : ℝ} (o : Origin p x) {g : p.slow.Chart}
    {M : ℕ} (h : p.Runs g p.length M) :
    (Profile.viewArc g).x (sampleTime g x M 1)=0 := by
  rw [o.half_time h,Profile.view_x,(normal_vertical o.opposite).2,zero_div]

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Origin.opposite
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Origin.hit
