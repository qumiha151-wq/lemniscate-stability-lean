import Migration.Carrier.PhaseLinear.SlowedBounds

/-! # The physical displacement has no loss from integrable forcing -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace PhaseLinear

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

variable {A B σ : ℝ}

namespace Dilation
variable (g : Dilation A B a b σ)

variable {P : MovingFrame.System} (G : Solver P A B)

variable {K : ℝ} (u : G.Bounds K)
include u

theorem point_bound (f : IntegralData a b) :
    OrderSum size 0 (fun i => (σ:ℂ)⁻¹ • g.massY G i f) ∧
    orderNorm size 0 (fun i => (σ:ℂ)⁻¹ • g.massY G i f) ≤ K * ‖f‖ := by
  obtain ⟨_,_,w,_,h⟩ := u.2 (lift g.inv.mass f)
  rw [(read_plain _).2,g.integral_inv_norm] at h
  have r (i : Slot) : ‖(σ:ℂ)⁻¹ • g.massY G i f‖ =
      σ⁻¹ * ‖G.ym (lift g.inv.mass f) i‖ := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg g.pos.le]
    exact congrArg (σ⁻¹ * ·) (g.path_norm _)
  obtain ⟨p,q⟩ := order_ratio w r
  refine ⟨p,q.trans_le ?_⟩
  apply (mul_le_mul_of_nonneg_left h (inv_pos.mpr g.pos).le).trans
  rw [mul_left_comm K,inv_mul_cancel_left₀ g.pos.ne']

end Dilation

end PhaseLinear

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.point_bound
