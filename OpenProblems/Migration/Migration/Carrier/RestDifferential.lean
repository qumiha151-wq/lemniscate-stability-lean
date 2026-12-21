import Migration.Carrier.WeightedDifferential

/-! # Only two terms survive in the differential of the logarithmic-slope remainder at zero -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {a b c : ℝ → ℂ} {A B D : ℂ} {s : ℝ}

theorem rest_d_zero (x : ℝ) (da₀ : HasDerivAt a A s) (db₀ : HasDerivAt b B s)
    (dc₀ : HasDerivAt c D s) (u : a s = 0) (v : b s = 0) :
    HasDerivAt (fun t => rest x (a t) (b t) (c t)) (D.im - k x*B.re) s := by
  have r := re_d da₀
  have i := im_d da₀
  have m := i.const_add (k x)
  apply ((((((im_d dc₀).sub ((r.const_mul 3).mul (im_d db₀))).sub ((re_d db₀).mul m)).add
    (((r.pow 2).const_mul 2).mul m)).add ((i.pow 2).const_mul (3/2*k x))).add
    ((i.pow 3).div_const 2)).congr_deriv
  simp [u,v,mul_comm]

theorem frozen_ratios (da₀ : HasDerivAt a A s) (db₀ : HasDerivAt b B s)
    (dc₀ : HasDerivAt c D s) (u : a s = 0) (v : b s = 0) :
    HasDerivAt (fun t => b t - (a t)^2) B s ∧
    HasDerivAt (fun t => c t - 3*a t*b t + 2*(a t)^3) D s := by
  constructor
  · apply (db₀.sub (da₀.pow 2)).congr_deriv
    simp [u]
  · apply ((dc₀.sub ((da₀.const_mul 3).mul db₀)).add ((da₀.pow 3).const_mul 2)).congr_deriv
    simp [u,v]

theorem frozen_rest (da₀ : HasDerivAt a A s) (db₀ : HasDerivAt b B s)
    (dc₀ : HasDerivAt c D s) (u : a s = 0) (v : b s = 0) (x : ℝ) :
    HasDerivAt (fun t => rest x (a t) (b t - (a t)^2)
      (c t - 3*a t*b t + 2*(a t)^3)) (D.im - k x*B.re) s := by
  obtain ⟨j,m⟩ := frozen_ratios da₀ db₀ dc₀ u v
  exact rest_d_zero x da₀ j m u (by simp [u,v])

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.rest_d_zero
#print axioms MigrationGeometry.Carrier.Modulation.frozen_rest
