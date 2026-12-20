import SolitonClassification.Counting.EveryHalfCell

/-! # The primitive wave count gives exactly the total limiting time of all turns -/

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

namespace Counting
open Series

variable {N M : ℕ} {p : Profile}

theorem clock_count (c : Periods N M p) :
    Cycles.duration p M=p.inflections 0 p.length*(period/2) := by
  rw [actual_count c.toCounted,Cycles.duration,←twice_mass,halfMass,Reflection.span]
  ring

theorem count_to_time (t : ℝ) (N : ℕ) :
    2*(N:ℝ)*(1+t^2)*kappaStar*(period/2)=N*lapTime t := by
  have i := cycle_pos
  have p := omega0_pos
  rw [←kappa_value,period,lapTime,quarterMass]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

theorem all_turns {s : Series} {t : ℝ} {m : ℕ → ℕ} (j : 0<N)
    (v : ∀ n, Periods N (m n) (s.p n))
    (h : Tendsto (fun n => (s.p n).inflections 0 (s.p n).length) atTop
      (𝓝 (2*(N:ℝ)*(1+t^2)*kappaStar))) :
    s.Many m (N*lapTime t) := by
  apply elapsed_many (mul_pos (by exact_mod_cast j) (turn_positive t))
  have b := h.mul_const (period/2)
  rw [count_to_time] at b
  exact b.congr fun n => (clock_count (v n)).symm

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.clock_count
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.count_to_time
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.all_turns
