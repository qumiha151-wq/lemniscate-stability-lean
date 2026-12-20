import SolitonClassification.Sheets.LiftedShear

/-! # The lifted state along the actual profile, with an arbitrary angle origin -/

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

def frameAt (r t : ℝ) : Frame := (bodyAt g t,(Profile.viewArc g).ψ (g.time t)-r)

theorem frame_d (r t : ℝ) :
    HasDerivAt (frameAt g r)
      (instantaneous (gain g t) (p.a-1) p.b (frameAt g r t) (p.slow.rate*t)) t := by
  have h := (projected g t).dψ.comp t (g.time_d t)
  rw [Arc.sample,Profile.view_θ,mul_right_comm,←gain] at h
  exact (body_d g t).prodMk (h.sub_const r)

theorem frame_period {M : ℕ} (k : p.Runs g p.length M) (r t : ℝ) :
    frameAt g r (t+duration p M)=addAngle (frameAt g r t) p.rotation := by
  refine Prod.ext (sampled_period g k t) ?_
  simp only [frameAt,addAngle,Cycles.duration,k.translate,Profile.exact_lift,p.physical_step]
  ring

theorem frame_offset (r s t : ℝ) :
    frameAt g (r+s) t=frameAt g r t-((0:Body),s) := by
  ext <;> simp [frameAt,sub_add_eq_sub_sub]

omit g in
theorem scale_vel (H w a b θ : ℝ) (z : Frame) :
    H • instantaneous (1/w) a b z θ=instantaneous (H/w) a b z θ := by
  exact Prod.ext (scaled_sample _ _ _ _ _ _ _ _) (by
    simp only [instantaneous,Prod.smul_snd,smul_eq_mul]
    ring)
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.frame_period
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.frame_d
