import Migration.SlopeFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
open Flow PhysicalModes GeometricRate ProjectedAngle Square
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- Use the velocity already present in the angular equation. Replacing
its zero-mean primitive by a supremum of the stress would cost one
extra power of the frequency. -/
theorem cubic_coeff {r : ℝ} {f : ℝ → ℝ} (rp : 0 < r)
    (t : Panel.Template r f) (x : ℝ) :
    7*|iteratedDeriv 3 f x| + 16*|iteratedDeriv 1 f x * iteratedDeriv 2 f x| +
    12*|iteratedDeriv 1 f x|^3 + 102/100*|tangentRate f x| ≤ 185*r^3 := by
  have a := t.bend x
  have b := t.slope x
  have c := t.raw rp x
  have u := t.drift x
  rw [rootJet,pow_one,abs_div,abs_of_pos rp,div_le_iff₀ rp] at a
  rw [rootJet,abs_div,abs_of_pos (pow_pos rp 2),div_le_iff₀ (pow_pos rp 2)] at b
  rw [scalarU,abs_div,abs_of_pos (pow_pos rp 3),div_le_iff₀ (pow_pos rp 3)] at u
  rw [abs_mul]
  have m := mul_le_mul a b (abs_nonneg _) (by positivity)
  have n := pow_le_pow_left₀ (abs_nonneg _) a 3
  linarith only [u,c,m,n,pow_pos rp 3]

theorem cubic_normal {γ T : ℝ → ℂ} {r : ℝ} {f : ℝ → ℝ}
    (g : ℂ) (small : ‖g‖ ≤ 1/100)
    (vel : ∀ x, deriv γ x = ((1:ℝ):ℂ)*(T x-g)) (unit : ∀ x, ‖T x‖ = 1)
    (turn : ∀ x, HasDerivAt T (((iteratedDeriv 1 f x:ℝ):ℂ)*Complex.I*T x) x)
    (rp : 0 < r) (t : Panel.Template r f) (x : ℝ) (Z : ℂ) {G : ℝ} (cap : ‖g‖ ≤ G) :
    |inner ℝ Z (normal γ x) + (force γ x -
      (iteratedDeriv 3 f x+(iteratedDeriv 1 f x)^3/2) *
        inner ℝ (Complex.I*T x) (normal γ x) +
      tangentRate f x * inner ℝ (T x) (normal γ x))| ≤ ‖Z‖ + G*(185*r^3) := by
  have a := closed_reference_force_defect (γ:=γ) (T:=T) (ρ:=1) zero_lt_one g small
    (iteratedDeriv 1 f) (iteratedDeriv 2 f) (iteratedDeriv 3 f) vel unit turn
    (diff_jet t.smooth 1) (diff_jet t.smooth 2) x (tangentRate f x)
  rw [one_pow,one_mul] at a
  have reg (y : ℝ) : deriv γ y ≠ 0 := by
    rw [vel,Complex.ofReal_one,one_mul]
    intro e
    have w := unit y
    rw [sub_eq_zero.mp e] at w
    linarith
  have p := abs_real_inner_le_norm Z (normal γ x)
  rw [normal_unit reg,mul_one] at p
  exact (abs_add_le ..).trans (add_le_add p (a.trans (mul_le_mul cap (cubic_coeff rp t x)
    (by positivity) ((norm_nonneg _).trans cap))))

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.cubic_coeff
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.cubic_normal
