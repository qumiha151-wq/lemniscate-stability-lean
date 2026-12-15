import Migration.MildIntegral
import Migration.MildTime

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


variable {a b : ℝ} {u g : ℝ → ℝ → ℂ}

theorem ModePath.window (p : ModePath a b u g) (hab : a ≤ b)
    (sa : ContDiff ℝ ∞ (u a)) (pa : Function.Periodic (u a) period)
    (sb : ContDiff ℝ ∞ (u b)) (pb : Function.Periodic (u b) period)
    {m : ℕ} (hm : m < 4) {A B : ℝ}
    (kernel_bound : ∀ {h : ℝ}, 0 < h → h ≤ 1/25 → Bounds m h A B)
    (small : b-a < (1/25:ℝ)^4) (hA : 0 ≤ A) {N : ℝ} (hN : 0 ≤ N)
    (cg : ∀ s ∈ Ioo a b, Continuous (g s))
    (pg : ∀ s ∈ Ioo a b, Function.Periodic (g s) period)
    (ng : ∀ s ∈ Ioo a b, ∀ y, ‖g s y‖ ≤ N) (x : ℝ) :
    ‖iteratedDeriv m (u b) x - readout m (b-a) (u a) x‖ ≤
      A*N*allowance m (b-a) := by
  let P := fun s => A*N*(-allowance m (b-s))
  let d := fun s => A*N*(1/root (b-s)^m)
  have cp : Continuous P := continuous_const.mul
    ((allowance_cont hm).comp (continuous_const.sub continuous_id')).neg
  have dp (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt P (d s) s :=
    (allowance_rate hm hs.2).const_mul _
  have cost : ∀ᶠ T in 𝓝[>] b, ∀ s ∈ Ioo a b, ‖readout m (T-s) (g s) x‖ ≤ d s := by
    have close : ∀ᶠ T in 𝓝[>] b, T < (1/25:ℝ)^4+a :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith only [small]))
    filter_upwards [close,self_mem_nhdsWithin] with T hT ht
    intro s hs
    have v := hs.2.trans (show b < T from ht)
    have hr := root_pos (sub_pos.mpr v)
    have sz := root_small (sub_nonneg.mpr v.le)
      (show T-s ≤ (1/25:ℝ)^4 by linarith only [hT,hs.1])
    have h := (kernel_bound hr sz).readout_sup hr (cg s hs) (pg s hs) (ng s hs) x
    rw [root_pow (sub_nonneg.mpr v.le)] at h
    unfold d
    rw [← mul_div_assoc,mul_one]
    apply h.trans
    exact div_le_div_of_nonneg_left (mul_nonneg hA hN) (pow_pos (root_pos (sub_pos.mpr hs.2)) m)
      (pow_le_pow_left₀ (root_pos (sub_pos.mpr hs.2)).le
        (root_le (sub_nonneg.mpr hs.2.le) (sub_le_sub (show b < T from ht).le le_rfl)) m)
  have e := p.envelope hab sa pa sb pb m x cp.continuousOn dp cost
  simpa only [P,sub_self,allowance_zero hm,neg_zero,mul_zero,zero_sub,mul_neg,neg_neg] using e

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.ModePath.window
