import Migration.Carrier.Macro.EnergyDerivatives

/-! # A positive integrating factor for the two-endpoint identity -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

variable {a b t k : ℝ}


def rate (a k t : ℝ) := exp (k*(t-a))
def factor (a k t : ℝ) := exp ((2/k)*rate a k t)

theorem rate_cont (a k : ℝ) : Continuous (rate a k) := by unfold rate; fun_prop

theorem rate_one (q : 0 < k) (h : a ≤ t) : 1 ≤ rate a k t :=
  Real.one_le_exp (mul_nonneg q.le (sub_nonneg.mpr h))

theorem rate_d (a k t : ℝ) : HasDerivAt (rate a k) (k*rate a k t) t := by
  have e := (((hasDerivAt_id' t).sub_const a).const_mul k).exp
  rw [mul_one,mul_comm _ k] at e
  exact e

theorem factor_d (q : 0 < k) (a t : ℝ) :
    HasDerivAt (factor a k) (factor a k t*(2*rate a k t)) t := by
  have r := ((rate_d a k t).const_mul (2/k)).exp
  rwa [← mul_assoc (2/k),div_mul_cancel₀ _ q.ne'] at r

theorem rigid {H G : ℝ → ℝ} (p : a ≤ b) (c : Continuous H)
    (l : H a = 0) (r : H b = 0)
    (d : ∀ x ∈ Ioo a b, HasDerivAt H (G x) x)
    (n : ∀ x ∈ Ioo a b, 0 ≤ G x) (h : t ∈ Ioo a b) : G t = 0 := by
  have m : MonotoneOn H (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := G) (convex_Icc a b) c.continuousOn
    · rw [interior_Icc]
      exact fun x s => (d x s).hasDerivWithinAt
    rwa [interior_Icc]
  have e : H =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds h.1 h.2] with x w
    exact le_antisymm ((m (Ioo_subset_Icc_self w) (right_mem_Icc.mpr p) w.2.le).trans_eq r)
      (l.symm.trans_le (m (left_mem_Icc.mpr p) (Ioo_subset_Icc_self w) w.1.le))
  exact (d t h).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq e)

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.factor_d
#print axioms MigrationGeometry.Carrier.Macro.rigid
