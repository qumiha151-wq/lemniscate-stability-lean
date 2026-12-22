import Migration.Carrier.PhaseLinear.SlowedEquation

/-! # Uniform bounds for the normalized unknown and its physical time derivative -/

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

theorem continuous_bound (f : ContinuousData a b) :
    Bounded (supScale a b) K f (fun i => g.supY G i f) (fun i => g.supZ G i f) := by
  rw [g.sup_y,g.sup_z]
  obtain ⟨z,y,h⟩ := u.1 (lift g.inv.path f)
  rw [(read_plain _).2,g.inv.continuous_norm] at h
  refine ⟨(g.path_order z).1,(g.path_order y).1,?_⟩
  exact ((congrArg₂ (·+·) (g.path_order z).2 (g.path_order y).2).trans_le h)

theorem integral_bound (f : IntegralData a b) :
    Bounded (massScale a b) K f (fun i => g.massY G i f) (fun i => g.massZ G i f) := by
  let y := fun i => g.massY G i f
  have m : (massScale a b).out ∘ y = g.mass ∘ G.xm (lift g.inv.mass f) := g.mass_included G f
  have z := g.mass_z G f
  obtain ⟨v,w,_,h,_⟩ := u.2 (lift g.inv.mass f)
  rw [(read_plain _).2,g.integral_inv_norm] at h
  unfold Bounded
  rw [m,z]
  refine ⟨(g.mass_order v).1,(g.mass_order w).1,?_⟩
  rw [(g.mass_order v).2,(g.mass_order w).2,← mul_add]
  apply (mul_le_mul_of_nonneg_left h (inv_pos.mpr g.pos).le).trans
  rw [mul_left_comm K,inv_mul_cancel_left₀ g.pos.ne']

end Dilation

end PhaseLinear

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.continuous_bound
#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.integral_bound
