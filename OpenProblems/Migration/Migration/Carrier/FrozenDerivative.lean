import Migration.Carrier.CellMotion

/-! # Differentiating the corrected density cancels every parameter variation except normal velocity -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Slice
variable {U : ℝ → Slice} {X Y : ℝ → ℝ → ℝ} {P t s : ℝ}

theorem Motion.modified_d (m : Motion U P X Y) (p : 0 < t) (s : ℝ) :
    HasDerivAt (fun r => (U t).corrected P (U r) (X r) (Y r) s)
      ((U t).σ s * (U t).force s * normalSpeed U X Y t s) t := by
  have b := m.rs.d p s
  have a := m.rt.d p s
  have z := m.rk.d p s
  have h := ((b.mul a.cos).sub_const (P/(2*π))).const_mul ((U t).sx s)
  have j := (b.mul a.sin).const_mul ((U t).sy s)
  have e := (a.const_mul ((U t).σ s * (U t).p s)).add ((b.mul z).const_mul ((U t).k s))
  have d := ((((m.rx.d p s).sub_const (P/(2*π)*s)).const_mul (-sin ((U t).θ s))).add
    ((m.ry.d p s).const_mul (cos ((U t).θ s)))).const_mul ((U t).σ s * (U t).force s)
  apply ((((((b.mul (z.pow 2)).div_const 2).add h).add j).sub e).add d).congr_deriv
  simp only [normalSpeed,sx,sy,Nat.cast_ofNat,Pi.pow_apply]
  linear_combination
    (((U t).k s^2/2) * velocity (fun r => (U r).σ) t s +
      (U t).p s * (U t).σ s * velocity (fun r => (U r).θ) t s) *
      Real.sin_sq_add_cos_sq ((U t).θ s)

theorem Motion.first_variation (m : Motion U P X Y) (p : 0 < t) :
    HasDerivAt (fun r => (U r).energy)
      ((U t).total (fun s => (U t).force s * normalSpeed U X Y t s)) t := by
  have k := m.corrected (U t)
  apply (k.integral p).congr_of_eventuallyEq
    (show (fun r => (U r).energy) =ᶠ[𝓝 t]
      fun r => ∫ s in (0:ℝ)..2*π, (U t).corrected P (U r) (X r) (Y r) s from by
        filter_upwards [lt_mem_nhds p] with r b
        exact ((U t).corrected_energy (m.track r b.le)
          (section_cont fun s => k.cont.continuousAt)).symm) |>.congr_deriv
  apply intervalIntegral.integral_congr
  intro s _
  exact (m.modified_d p s).deriv.trans (mul_assoc _ _ _)

end Slice

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Slice.Motion.modified_d
#print axioms MigrationGeometry.Carrier.Slice.Motion.first_variation
