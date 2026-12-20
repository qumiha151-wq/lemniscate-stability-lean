import SolitonClassification.Cycles.PhysicalStep

/-! # Apply the local variation theorem directly to sampled differential equations -/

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
namespace Discrete

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace E]
    {F : P × E → V} {U : Set (P × E)} {b : Sampler V E}
    {p : P} {x : E}

def shortMap (H : Start P E → E) (r : ℕ → P) (c : ℕ → ℝ) (n : ℕ) :=
  flow H (c n)⁻¹ (r n)

theorem LocalStep.pulse {H : Start P E → E} {r : ℕ → P} {c : ℕ → ℝ} {W : E → E}
    (s : LocalStep b F U p x H) (t : Tendsto c atTop atTop) (u : Tendsto r atTop (𝓝 p))
    (h : (fun y => frozen b (F (p,y)) 1) =ᶠ[𝓝 x] W) :
    Pulse (shortMap H r c) x c (W x) (fderiv ℝ W x) := by
  refine SmoothStep.pulse (H:=H) (p:=fun n => ((c n)⁻¹,r n))
    ⟨s.smooth,s.slice.trans h,t.inv_tendsto_atTop.prodMk_nhds u,?_⟩ t
  intro y _
  filter_upwards [t.eventually (eventually_gt_atTop 0)] with n j
  rw [shortMap,flow,add_sub_cancel_left,smul_inv_smul₀ j.ne']

theorem LocalStep.eventually {H : Start P E → E} {r : ℕ → P} {c : ℕ → ℝ} {y : ℕ → E}
    (s : LocalStep b F U p x H) (t : Tendsto c atTop atTop) (u : Tendsto r atTop (𝓝 p))
    (h : Tendsto y atTop (𝓝 x)) :
    ∀ᶠ n in atTop, Gives b F U H (((c n)⁻¹,r n),y n) :=
  ((t.inv_tendsto_atTop.prodMk_nhds u).prodMk_nhds h).eventually s.solves

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.LocalStep.pulse
