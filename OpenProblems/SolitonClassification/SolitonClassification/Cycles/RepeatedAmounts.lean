import SolitonClassification.Cycles.AllDivisors

/-! # Count angles and fast periods across a repeated support interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror

variable {p : Profile} {L : ℝ} {d : ℕ} (h : IndexOf p L d)
include h

theorem repeated_angle : p.rotation=d*angleAtLength p L := by
  have f (s : ℝ) : cumulative p.c.k (s+L)=cumulative p.c.k s+angleAtLength p L := by
    have v := h.least.1.2.intervalIntegral_add_eq s 0
    rw [zero_add,←cumulative_sub p.curvature_cont] at v
    exact sub_eq_iff_eq_add'.mp v
  rw [Profile.rotation,h.total]
  simpa only [cumulative,zero_add,intervalIntegral.integral_same] using repeat_angle f d 0

omit h in
theorem angle_physical : p.totalTurn (L/p.A)=angleAtLength p L := by
  rw [Profile.totalTurn,mul_div_cancel₀ _ p.Ap.ne'];rfl

omit h in
theorem waves_scale {g : p.slow.Chart} {m M : ℕ} {u v : ℝ}
    (a : p.Runs g u m) (b : p.Runs g v M) {j : ℕ} (l : v=j*u) :
    M=j*m := by
  have q := repeat_angle a.translate j 0
  rw [←l,←b.translate] at q
  have i := add_left_cancel (g.time.injective q).symm
  rw [←mul_assoc] at i
  exact_mod_cast mul_right_cancel₀ p.slow.step_pos.ne' i

theorem base_count {g : p.slow.Chart} {m M N : ℕ}
    (c : Mirror.Counted N M p) (b : p.Runs g (L/p.A) m) :
    M=d*m := by
  apply waves_scale b (c.runs g)
  rw [Profile.length,h.total,mul_div_assoc]

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.repeated_angle
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.waves_scale
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.base_count
