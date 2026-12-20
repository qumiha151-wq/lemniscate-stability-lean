import SolitonClassification.Ray.SymmetricLimit

/-! # Two arclength parametrizations that exactly partition one full period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def diameterLine (u : ℝ) : ℂ × ℂ := (u,0)
def wave (u : ℝ) : ℂ × ℂ := (-u,-((topHeight*(1-u^2):ℝ):ℂ))

theorem diameterLine_flip (u : ℝ) : diameterLine (-u) = flipPair (diameterLine u) := by
  simp [diameterLine,flipPair]

theorem wave_flip (u : ℝ) : wave (-u) = flipPair (wave u) := by
  simp [wave,flipPair]

namespace Trip

variable {L q c : ℝ} (p : Trip L q c)

def sample (s : ℝ) := (p.z.x.X s/(p.z.R:ℂ)^3,p.z.x.S s/(p.z.R:ℂ)^6)
def first (u : ℝ) := p.sample (p.z.R^3*u)
def second (u : ℝ) := p.sample (p.half + (p.z.R^3*p.t)*u)

theorem first_flip (u : ℝ) : p.first (-u) = flipPair (p.first u) := by
  simp only [first,sample,mul_neg,(p.parity _).2.1,(p.parity _).2.2,flipPair]
  simp [neg_div]

theorem second_flip (u : ℝ) : p.second (-u) = flipPair (p.second u) := by
  have d : p.half+p.z.R^3*p.t*(-u) = p.length-(p.half+p.z.R^3*p.t*u) := by
    unfold length
    ring
  simp only [second,sample,d,(p.mirror _).2.1,(p.mirror _).2.2,flipPair]
  simp [neg_div]

theorem second_eq (u : ℝ) : p.second u =
    (p.z.motion.Y ((1+u)*p.t),p.z.motion.W ((1+u)*p.t)) := by
  unfold second sample half
  rw [Run.motionY,Run.motionW,Shot.path,Shot.force,Run.time,
    show p.z.R^3*(1+p.t)+p.z.R^3*p.t*u=p.z.R^3*(1+(1+u)*p.t) by ring]

theorem partition : p.first 1 = p.second (-1) ∧ p.second 1 = p.first (-1) ∧
    2*p.z.R^3 + 2*(p.z.R^3*p.t) = p.length ∧ 0 < p.z.R^3*p.t := by
  have r := p.z.pos
  have t := left_pos.trans_le p.times.1
  have a : p.first 1 = p.second (-1) := by
    unfold first second half Run.time
    rw [show p.z.R^3*(1+p.t)+p.z.R^3*p.t*(-1) = p.z.R^3*1 by ring]
  exact ⟨a,by rw [p.first_flip,a,p.second_flip]; simp [flipPair],
    by unfold length half Run.time;ring, by positivity⟩

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.partition
