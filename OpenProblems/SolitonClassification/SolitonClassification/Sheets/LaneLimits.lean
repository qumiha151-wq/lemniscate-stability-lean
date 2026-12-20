import SolitonClassification.Sheets.LaneVelocity

/-! # Joint derivative limits as the base point and observation phase vary -/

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

variable {s : Series} {θ : ℝ} {a d β : ℕ → ℝ} {z : Frame}

theorem lane_speeds (k : Zero θ) (v : s.Sampled d θ)
    (h : Tendsto (s.atFrame a d) atTop (𝓝 z)) (i : 0<z.1.2) (u : Tendsto β atTop (𝓝 z.2))
    (o : ℕ → ℂ) (t : ℝ) :
    Tendsto (fun x => deriv (s.lane θ a d β o x.1).X x.2) (focus t) (𝓝 (factor z*M t^2)) ∧
    Tendsto (fun x => deriv (s.lane θ a d β o x.1).Y x.2) (focus t) (𝓝 (factor z*V t)) := by
  have r := speed_limit v h i t
  have q := offset_limit v h i u t
  have b : Tendsto (@Prod.snd ℕ ℝ) (focus t) (𝓝 t) := tendsto_snd
  have e := (show Tendsto Prod.fst (focus t) atTop from tendsto_fst).eventually v
  have f := ((M_c.tendsto t).comp b).pow 2
  have j := (V_c.tendsto t).comp b
  have A := r.mul ((((continuous_cos.tendsto 0).comp q).mul f).add ((((continuous_sin.tendsto 0).comp q).const_mul (atPhase vW θ)).mul j))
  have B := r.mul ((((continuous_cos.tendsto 0).comp q).mul j).sub ((((continuous_sin.tendsto 0).comp q).const_mul (atPhase vW θ)).mul f))
  simp only [cos_zero,one_mul,sin_zero,mul_zero,zero_mul,add_zero,sub_zero] at A B
  constructor
  · exact A.congr' (e.mono fun x w => (lane_d (s:=s) (a:=a) (β:=β) (o:=o) k w x.2).1.deriv.symm)
  · exact B.congr' (e.mono fun x w => (lane_d (s:=s) (a:=a) (β:=β) (o:=o) k w x.2).2.deriv.symm)

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.lane_speeds
