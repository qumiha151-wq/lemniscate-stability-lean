import SolitonClassification.Ray.PeriodTest

/-! # The positional period is minimal by the lifted angle increment -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Trip

variable {L q c : ℝ} (p : Trip L q c)

theorem angle_increment {a : ℝ} (j : Function.Periodic p.z.x.X a) :
    p.length * p.z.x.θ a = (2*π)*a := by
  let f (s : ℝ) := p.length*p.z.x.θ s - 2*π*s
  have c : Continuous p.z.x.θ :=
    continuous_iff_continuousAt.mpr (fun t => (p.z.x.turn t).continuousAt)
  have g : Function.Periodic f p.length := by
    intro s
    unfold f
    rw [(p.support_periods s).2.2]
    ring
  obtain ⟨s,m⟩ := periodic_max p.length_pos (by unfold f; fun_prop) g
  have d (t) : f (t+a) = f t + (p.length*p.z.x.θ a - 2*π*a) := by
    unfold f
    rw [(p.z.x.angle_period j).2 t]
    ring
  have i := d (s-a)
  rw [sub_add_cancel] at i
  linarith only [m (s+a),m (s-a),i,d s]

theorem primitive {a : ℝ} (u : 0 < a) (j : Function.Periodic p.z.x.X a) : p.length ≤ a := by
  by_contra! h
  have d := p.angle_increment j
  have k := p.length_pos
  have v : 0 < p.z.x.θ a := pos_of_mul_pos_right (d.symm ▸
    (show 0 < 2*π*a by positivity)) k.le
  have b : p.z.x.θ a < 2*π := by
    apply lt_of_mul_lt_mul_left _ k.le
    linarith only [mul_lt_mul_of_pos_left h (by positivity : 0 < 2*π),d]
  have w := spin_eq_one_near (by linarith [pi_pos] : -(2*π) < p.z.x.θ a)
    b (p.z.x.angle_period j).1
  exact v.ne w.symm

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.primitive
