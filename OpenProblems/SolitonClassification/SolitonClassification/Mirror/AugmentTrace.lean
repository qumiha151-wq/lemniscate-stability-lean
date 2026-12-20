import SolitonClassification.Mirror.TraceEquations

/-! # Recover the fifth coordinate by quadrature along the observed curve -/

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

variable {p : Profile} (g : p.slow.Chart) (x : ℝ) (M : ℕ)

def traceDefect (s : ℝ) := traceRate g x M s/traceW g x M s*
  atPhase (signal (traceX g x M s) (traceY g x M s) (traceAngle g x M s)) (phase M*s)

def observed (s : ℝ) : State :=
  ((traceX g x M s,traceY g x M s),(traceW g x M s,traceAngle g x M s),
    cumulative (traceDefect g x M) s)

theorem traceRate_c : Continuous (traceRate g x M) :=
  ((Profile.clockFactor_c g (g.time.symm x)).comp
    (continuous_id'.const_mul (halfMass p M))).const_mul _

variable {x}
theorem Origin.defect_c (o : Origin p x) : Continuous (traceDefect g x M) := by
  have a := continuous_iff_continuousAt.mpr fun s => (o.traceX_d g M s).continuousAt
  have b := continuous_iff_continuousAt.mpr fun s => (o.traceY_d g M s).continuousAt
  have c := continuous_iff_continuousAt.mpr fun s => (o.traceW_d g M s).continuousAt
  have d := continuous_iff_continuousAt.mpr fun s => (o.traceAngle_d g M s).continuousAt
  have j := signal_cd.continuous.comp ((a.prodMk b).prodMk ((c.prodMk d).prodMk
    (continuous_const (y:=(0:ℝ)))))
  exact ((traceRate_c g x M).div c (fun s => (traceW_pos g x M s).ne')).mul
    (j.eval ((AddCircle.continuous_mk' cycle).comp (continuous_id'.const_mul (phase M))))

theorem Origin.observed_d (o : Origin p x) (s : ℝ) :
    HasDerivAt (observed g x M)
      (actual (traceRate g x M s) (traceX g x M s) (traceY g x M s)
        (traceW g x M s) (traceAngle g x M s) (phase M*s)) s :=
  ((o.traceX_d g M s).prodMk (o.traceY_d g M s)).prodMk
    (((o.traceW_d g M s).prodMk (o.traceAngle_d g M s)).prodMk
      (cumulative_d (o.defect_c g M) s))

theorem Origin.observed_init (o : Origin p x) :
    observed g x M 0=initial (markRatio p x) := by
  rw [observed,traceX,traceY,traceW,traceAngle,start_time,(o.marked_data g).1,
    (o.marked_data g).2,Profile.view_w,div_self o.live.ne',sub_self,initial]
  simp [cumulative]

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Origin.observed_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Origin.observed_init
