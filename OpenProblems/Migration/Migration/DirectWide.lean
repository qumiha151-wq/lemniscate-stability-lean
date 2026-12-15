import Migration.DirectLight

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace MirrorPath
variable {P : ℕ → Panel} {k : ℕ → ℝ}

def profiles (P : ℕ → Panel) (k : ℕ → ℝ) (i : ℕ) := (P i).profile (k i)

variable (h : MirrorPath P k)
include h

theorem wide : Wide P k (profiles P k) := by
  refine ⟨fun i hi => ⟨(h.roots i hi).1,(h.roots i hi).2.trans (by norm_num)⟩,
    fun i hi s hs => (h.radius i hi s hs).2,?_⟩
  intro i hi s hs j hj v hv le gap
  have e := h.scales i hi s hs j hj v hv le gap
  have pi := h.positive i hi
  have pj := h.positive j hj
  exact (((h.mirror j hj v hv).buffered pj).expand (by positivity) e).nearby
    hv (h.close j hj v hv) pi pj (by linarith only [e,pi])

theorem projection : CloseLaunch P k (profiles P k) := by
  intro i hi s hs
  exact initial_shift hs (h.close i hi s hs) (by linarith only [(h.roots i hi).1])
    (h.roots i hi).2 ((h.mirror i hi s hs).template (h.positive i hi))

theorem data : UniformData P k (profiles P k) := by
  apply h.wide.make_data h.projection (fun _ _ => continuous_profile _ _)
  intro i hi s hs
  exact (h.mirror i hi s (Ioo_subset_Icc_self hs)).matrix (h.positive i hi)

theorem source : SmallSource P k := by
  intro i hi s hs j ij hj v hv pos short
  have mem := Ioo_subset_Icc_self hv
  have scale := (h.wide.adjacent i hi s hs j hj v mem pos.le short).ratio
  have e := pow_le_pow_left₀ (h.positive j hj).le scale 4
  have q := h.plan.expense_local h.wide h.cap ij hj hs mem short
  unfold amplitude
  have r := mul_le_mul_of_nonneg_left q (Real.sqrt_nonneg ((P j).loadMass v/period))
  linarith only [e,r,h.peak j hj v mem,pow_pos (h.positive i hi) 4]

end MirrorPath

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.MirrorPath.wide
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.MirrorPath.projection
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.MirrorPath.data
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.MirrorPath.source
