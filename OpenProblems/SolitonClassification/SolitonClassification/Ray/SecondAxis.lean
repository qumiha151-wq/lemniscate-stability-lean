import SolitonClassification.Ray.ReturnTrip

/-! # The matched endpoint is a second symmetry point with tangent angle π -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Trip

variable {L q c : ℝ} (p : Trip L q c)

def half := p.z.time p.t
def length := 2*p.half

theorem half_pos : 0 < p.half := by
  have h := p.z.pos
  have a := left_pos.trans_le p.times.1
  unfold half Run.time
  positivity

theorem peak : p.z.motion.m p.t = 1 ∧ p.z.motion.v p.t = 0 := by
  obtain ⟨a,b⟩ := p.z.exact_oval right_pos p.clear p.t
    ⟨left_pos.le.trans p.times.1,p.times.2⟩
  rw [p.cycle_eq,M_p.nat_mul p.n,crest_data.1] at a
  rw [p.cycle_eq,V_p.nat_mul p.n,crest_data.2] at b
  exact ⟨a.symm,b.symm⟩

theorem turn : p.z.x.θ p.half = π := by
  have d := p.angle
  rw [Run.heading,p.peak.2,arcsin_zero,add_zero] at d
  exact d

theorem tangent : p.z.x.T p.half = -1 := by
  rw [Shot.T,p.turn]
  exact spin_pi

theorem velocity : p.z.x.v p.half = 0 := by
  have h := p.z.floor_pos.trans (p.clear p.t ⟨left_pos.le.trans p.times.1,p.times.2⟩)
  have j : p.z.motion.J p.t = 0 := (div_eq_zero_iff.mp p.peak.2).resolve_right h.ne'
  exact (div_eq_zero_iff.mp j).resolve_right (pow_ne_zero 6 p.z.pos.ne')

theorem axis : p.z.x.G p.half = 0 := by
  have v := p.horizontal
  change (p.z.x.X p.half / (p.z.R:ℂ)^3).re = 0 at v
  rw [← Complex.ofReal_pow,Complex.div_ofReal_re,Shot.X,p.tangent] at v
  have y := (div_eq_zero_iff.mp v).resolve_right (pow_ne_zero 3 p.z.pos.ne')
  simpa using y

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.peak
#print axioms ClosedSimilarity.Limits.Ray.Trip.turn
#print axioms ClosedSimilarity.Limits.Ray.Trip.velocity
#print axioms ClosedSimilarity.Limits.Ray.Trip.axis
