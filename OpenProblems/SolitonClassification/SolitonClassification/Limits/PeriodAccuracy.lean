import SolitonClassification.Limits.PhaseTail

/-! # A second-order count law uniform even on arbitrarily long support periods -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Profile.Runs
variable {p : Profile} {a : p.slow.Chart} {u : ℝ} {k : ℕ} (r : p.Runs a u k)
include r

theorem defect_difference (x : ℝ) :
    p.phaseDefect a (x+u)-p.phaseDefect a x =
      p.H*((2:ℝ)*k*cycle-p.H*(∫ y in x..x+u, p.slow.r y)) := by
  rw [phaseDefect,phaseDefect,p.phaseContact_period r.lap x,r.advance x,
    ←cumulative_sub p.slow.r_c,Motion.step]
  have i := p.slow.rate_pos
  field_simp;ring

theorem defect_control {δ : ℝ} (d : 0<δ) (v : δ≤p.minimumStress) (x : ℝ) :
    p.H*|(2:ℝ)*k*cycle-p.H*(∫ y in x..x+u, p.slow.r y)|≤phasePrice δ*u := by
  obtain ⟨_,_,_,g⟩ := p.least_stress
  have m := derivative_increment (f:=p.phaseDefect a) (le_add_of_nonneg_right r.lap.positive.le)
    (fun t _ => ⟨_,p.phaseDefect_d a t,p.tail_bound d (v.trans (g t))⟩) (s:=x)
  rwa [increment,r.defect_difference,abs_mul,abs_of_pos p.Hp,add_sub_cancel_left] at m

theorem count_control {δ : ℝ} (d : 0<δ) (v : δ≤p.minimumStress) (x : ℝ) :
    |p.inflections x (x+u)-p.arcFrequency x (x+u)|≤phasePrice δ*u/(cycle*p.H^2) := by
  have h := p.Hp
  have l := cycle_pos
  rw [r.changes,arcFrequency,div_sub_div _ _ h.ne' l.ne',abs_div,
    abs_of_pos (mul_pos h l),div_le_div_iff₀ (mul_pos h l) (by positivity)]
  convert mul_le_mul_of_nonneg_right (r.defect_control d v x) (mul_pos h l).le using 1
  ring

end Profile.Runs

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.Runs.count_control
