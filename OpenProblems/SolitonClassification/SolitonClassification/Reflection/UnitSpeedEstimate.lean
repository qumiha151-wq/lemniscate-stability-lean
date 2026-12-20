import SolitonClassification.Reflection.WindowGrowth

/-! # Distance control from a unit derivative for the circle and for each actual curve -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Oval

theorem unit_speed {f g : ℝ → ℂ} (h : ∀ t, HasDerivAt f (g t) t)
    (b : ∀ t, ‖g t‖=1) (s t : ℝ) : dist (f s) (f t)≤|s-t| := by
  have p : LipschitzWith 1 f := lipschitzWith_of_nnnorm_deriv_le
    (fun x => (h x).differentiableAt) (fun x => by
      rw [(h x).deriv]
      exact_mod_cast (b x).le)
  simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using p.dist_le_mul s t

theorem spin_lip (s t : ℝ) : dist (spin s) (spin t)≤|s-t| := by
  have h (x : ℝ) : HasDerivAt spin (Complex.I*spin x) x := by
    apply (((hasDerivAt_id' x).ofReal_comp.mul_const Complex.I).cexp).congr_deriv
    rw [spin];push_cast;ring
  exact unit_speed h (fun x => by rw [norm_mul,Complex.norm_I,spin_unit,one_mul]) s t

theorem curve_lip (p : Journey) (s t : ℝ) : dist (p.curve s) (p.curve t)≤|s-t| :=
  unit_speed p.curve_d (fun x => p.length_one (p.parameter x)) s t

theorem loss_le (p : Journey) : ‖spin p.turn+1‖≤|p.turn-π| := by
  simpa only [dist_eq_norm,spin_pi,sub_neg_eq_add] using spin_lip p.turn π

end Oval

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.spin_lip
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.curve_lip
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.loss_le
