import SolitonClassification.Sheets.PrimitiveLimit

/-! # Convergence to the primitive and the rising oscillator on arbitrary bounded offsets -/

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

namespace Series

open LocalArc

structure Located (s : Series) (θ : ℝ) (a d β : ℕ → ℝ) (z : Frame) : Prop where
  zero : Zero θ
  sample : s.Sampled d θ
  state : Tendsto (s.atFrame a d) atTop (𝓝 z)
  live : 0<z.1.2
  aligned : Tendsto β atTop (𝓝 z.2)

variable {s : Series} {θ : ℝ} {a d β : ℕ → ℝ} {z : Frame}
    (h : s.Located θ a d β z)

theorem Located.speed (o : ℕ → ℂ) (t : ℝ) (h : s.Located θ a d β z) :
    Tendsto (fun x => deriv (s.lane θ a d β o x.1).X x.2) (focus t) (𝓝 (factor z*M t^2)) ∧
    Tendsto (fun x => deriv (s.lane θ a d β o x.1).Y x.2) (focus t) (𝓝 (factor z*V t)) :=
  lane_speeds h.zero h.sample h.state h.live h.aligned o t

include h

theorem Located.motion (o : ℕ → ℂ) (t : ℝ) :
    Tendsto (fun x => (s.lane θ a d β o x.1).X x.2-(s.lane θ a d β o x.1).X 0)
      (focus t) (𝓝 (factor z*travel t)) ∧
    Tendsto (fun x => (s.lane θ a d β o x.1).Y x.2-(s.lane θ a d β o x.1).Y 0)
      (focus t) (𝓝 (factor z*M t)) := by
  have l := lane_diff (a:=a) (β:=β) (o:=o) h.zero h.sample
  constructor
  · exact primitive_limit (F:=fun n => (s.lane θ a d β o n).X) (G:=fun x => factor z*travel x)
      (g:=fun x => factor z*M x^2) (l.mono fun _ p => p.1)
      (fun x => (travel_d x).const_mul _) (continuous_const.mul (M_c.pow 2))
      (by simp) (fun x => (h.speed o x).1) t
  · exact primitive_limit (F:=fun n => (s.lane θ a d β o n).Y) (G:=fun x => factor z*M x)
      (g:=fun x => factor z*V x) (l.mono fun _ p => p.2)
      (fun x => (M_d x).const_mul _) (continuous_const.mul V_c)
      (by simp [origin_data.1]) (fun x => (h.speed o x).2) t

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Located.motion
