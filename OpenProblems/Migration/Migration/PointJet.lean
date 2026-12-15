import Migration.PointError

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- Vertical component of the forward uniform velocity at x=0.
The two trigonometric functions are evaluated only at this one point. -/
def liftRate (f : ℝ → ℝ) :=
  tangentRate f 0 * Real.sin (f 0) + normalRate f 0 * Real.cos (f 0)

theorem liftRate_eq (f : ℝ → ℝ) : (AngleRecovery.velocity f 0).im = liftRate f := by
  rw [AngleRecovery.velocity,direction,Complex.exp_mul_I]
  simp [Complex.real_smul,Complex.mul_im,Complex.mul_re,liftRate]
  rw [←Complex.ofReal_cos,←Complex.ofReal_sin,Complex.ofReal_re,Complex.ofReal_re]

theorem liftRate_bound {f : ℝ → ℝ} {k : ℝ} (h : Square.MirrorCheck k f)
    (kp : 0 < k) : |liftRate f| ≤ 16*k^3 := by
  have u := h.drift kp 0
  rw [abs_div,abs_of_pos (pow_pos kp 3),div_le_iff₀ (pow_pos kp 3),scalarU] at u
  have v := h.first 0
  have w := h.third 0
  rw [Square.rootJet,abs_div,pow_one,abs_of_pos kp,div_le_iff₀ kp,one_mul] at v
  rw [Square.rootJet,abs_div,abs_of_pos (pow_pos kp 3),div_le_iff₀ (pow_pos kp 3)] at w
  have z : |normalRate f 0| ≤ 2*k^3 := by
    rw [normalRate,abs_neg]
    apply (abs_add_le ..).trans
    rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [w,pow_le_pow_left₀ (abs_nonneg _) v 3,pow_pos kp 3]
  unfold liftRate
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  have c := mul_le_mul u (Real.abs_sin_le_one (f 0)) (abs_nonneg _) (by positivity)
  have d := mul_le_mul z (Real.abs_cos_le_one (f 0)) (abs_nonneg _) (by positivity)
  linarith only [c,d]

open Panel

variable (F : ℕ → AngularPiece) (i : ℕ)

def mark (s : ℝ) := ((path F i).b s).im

theorem dmark (s : ℝ) :
    HasDerivAt (mark F i)
      ((F i).radius (input F i) s * ((F i).localVelocity s 0).im) s := by
  let P := path F i
  have h : HasDerivAt (fun t => P.Y t 0)
      ((F i).radius (input F i) s • (F i).localVelocity s 0) s :=
    (F i).velocity (input F i) _ (offset_pos F 453 Seed.anchor i) s 0
  have eq : (fun t => P.Y t 0) = P.b := funext (raw_properties P.sf P.sr P.sb P.pf).2.2.1
  rw [eq] at h
  exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h).congr_deriv (by
    simp only [Complex.imCLM_apply,Complex.real_smul,Complex.mul_im,Complex.ofReal_im,
      Complex.ofReal_re,zero_mul,add_zero])

theorem rate_error {s A : ℝ} (a : 0 < A)
    (v : (F i).defectSize s ≤ A) :
    |((F i).localVelocity s 0).im + liftRate ((F i).f s)| ≤ 14*A := by
  rw [←liftRate_eq,←Complex.add_im]
  exact (Complex.abs_im_le_norm _).trans (mismatch_zero (F i) s a v)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.liftRate_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.liftRate_bound
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.dmark
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.rate_error
