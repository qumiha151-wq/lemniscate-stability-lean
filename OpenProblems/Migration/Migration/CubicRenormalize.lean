import Migration.CubicExtension

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
open Flow PhysicalModes GeometricRate ProjectedAngle Square
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def scaledChord (e : ℝ → ℝ) (g : ℝ → ℂ) (v : ℝ) := (Real.exp (e v):ℂ)*g v

theorem scaled_deriv {e : ℝ → ℝ} {g : ℝ → ℂ} {v S L d : ℝ}
    (de : HasDerivAt e d v) (dg : DifferentiableAt ℝ g v)
    (hp : 0 < S) (top : Real.exp (e v) ≤ 2) (size : ‖g v‖ ≤ 1)
    (delta : |S*(d-L)| ≤ 1/50000)
    (small : S * ‖(L:ℂ)*g v + deriv g v‖ ≤ 1/100000) :
    DifferentiableAt ℝ (scaledChord e g) v ∧
      ‖deriv (scaledChord e g) v‖ ≤ (1/10000)/S := by
  have der : HasDerivAt (scaledChord e g)
      ((Real.exp (e v):ℂ) * ((((d-L:ℝ):ℂ)*g v) + ((L:ℂ)*g v + deriv g v))) v := by
    apply (de.exp.ofReal_comp.mul dg.hasDerivAt).congr_deriv
    rw [Complex.ofReal_mul,Complex.ofReal_sub]
    ring
  refine ⟨der.differentiableAt,?_⟩
  rw [der.deriv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    le_div_iff₀ hp]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul top (norm_add_le _ _)
    (norm_nonneg _) (by norm_num)) hp.le)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_mul,abs_of_pos hp] at delta
  have a := mul_le_of_le_one_right (abs_nonneg (d-L)) size
  linarith only [mul_le_mul_of_nonneg_left a hp.le,delta,small]

theorem scaled_change {e : ℝ → ℝ} {g : ℝ → ℂ} {s S : ℝ}
    (hp : 0 < S) (hs : s ∈ Icc 0 S)
    (sl : ∀ v ∈ Icc 0 S, DifferentiableAt ℝ (scaledChord e g) v ∧
      ‖deriv (scaledChord e g) v‖ ≤ (1/10000)/S) :
    Real.exp (e s)*‖g s‖ ≤ Real.exp (e S)*‖g S‖ + 1/10000 := by
  have h := (convex_Icc (0:ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=scaledChord e g) (fun u hu => (sl u hu).1.hasDerivAt.hasDerivWithinAt)
    (fun u hu => (sl u hu).2) hs (right_mem_Icc.mpr hp.le)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2),norm_sub_rev] at h
  have a := (norm_le_norm_sub_add (scaledChord e g s) (scaledChord e g S)).trans
    (add_le_add h le_rfl)
  have w := mul_le_mul_of_nonneg_left (sub_le_self S hs.1)
    (show 0 ≤ (1/10000)/S by positivity)
  rw [div_mul_cancel₀ _ hp.ne'] at w
  simp only [scaledChord,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at a
  linarith only [a,w]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.scaled_deriv
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.scaled_change
