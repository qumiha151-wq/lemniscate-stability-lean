import SolitonClassification.Ray.PrimitiveTrip

/-! # Embedding the primitive solutions into the normalized profile class -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Trip

variable {L q c : ℝ} (p : Trip L q c)

theorem varies : ¬∃ k, ∀ s, p.curve.k s = k := by
  rintro ⟨k,e⟩
  have d := p.z.x.dk (p.z.time 0)
  rw [show p.z.x.k = fun _ => k from funext e] at d
  have y := d.unique (hasDerivAt_const _ _)
  have a : 0 < (p.z.x.v (p.z.time 0)/p.z.R^6)/p.z.motion.w 0 := p.z.start_v
  rw [y,zero_div,zero_div] at a
  exact lt_irrefl _ a

theorem maxS : ∃ s, ∀ t, ‖p.z.x.S t‖ ≤ ‖p.z.x.S s‖ :=
  periodic_max p.length_pos
    ((show Continuous p.z.x.S from
      continuous_iff_continuousAt.mpr (fun t => (p.z.x.dS t).continuousAt)).norm)
    (fun t => congrArg norm (p.closes t).2.2)

theorem curve_stress (s : ℝ) : Radius.stress p.curve s = ‖p.z.x.S s‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (p.z.x.S s)),p.z.x.normS]
  rfl

def profile : Profile where
  c := p.curve
  a := 1
  b := 0
  o := p.maxS.choose
  law t := by rw [p.law];ring
  normalized := Or.inr rfl
  varies := p.varies
  peak t := by rw [p.curve_stress,p.curve_stress]; exact p.maxS.choose_spec t

theorem rotation : p.profile.rotation = 2*π := by
  have c : Continuous p.z.x.k := p.z.x.k_smooth.continuous
  change (∫ s in (0:ℝ)..p.length, p.z.x.k s) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => p.z.x.turn s) (c.intervalIntegrable _ _),p.total_turn,p.z.x.θ0,sub_zero]

theorem peak_eq : p.profile.H = ‖p.z.x.S p.profile.o‖ :=
  p.curve_stress _

theorem peak_le (t) : ‖p.z.x.S t‖ ≤ p.profile.H := by
  rw [p.peak_eq]
  exact p.maxS.choose_spec t
end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.profile
#print axioms ClosedSimilarity.Limits.Ray.Trip.rotation
#print axioms ClosedSimilarity.Limits.Ray.Trip.peak_eq
