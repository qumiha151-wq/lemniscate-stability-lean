import Migration.NormalJacobiEnergy

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi

/-- The energy of a true normal variation, integrated once in the curvature
coefficient so only curvature and its first derivative occur in the form. -/
def reducedForm (k w z z₁ z₂ : ℝ) : ℝ :=
  -z₂^2 + (5/2)*k^2*z₁^2 + 7*k*w*z*z₁ + (w^2/2-(5/4)*k^4)*z^2

theorem integrated_reducedForm (k k₁ k₂ z z₁ z₂ z₃ z₄ : ℝ → ℝ) (L : ℝ)
    (hk : ∀x,HasDerivAt k (k₁ x) x) (hk₁ : ∀x,HasDerivAt k₁ (k₂ x) x)
    (hz : ∀x,HasDerivAt z (z₁ x) x) (hz₁ : ∀x,HasDerivAt z₁ (z₂ x) x)
    (hz₂ : ∀x,HasDerivAt z₂ (z₃ x) x) (hz₃ : ∀x,HasDerivAt z₃ (z₄ x) x)
    (ck₂ : Continuous k₂) (cz₄ : Continuous z₄)
    (pk : k L=k 0) (pk₁ : k₁ L=k₁ 0) (pz : z L=z 0)
    (pz₁ : z₁ L=z₁ 0) (pz₂ : z₂ L=z₂ 0) (pz₃ : z₃ L=z₃ 0) :
    (∫x in (0:ℝ)..L,pairing (k x) (k₁ x) (k₂ x) (z x) (z₁ x) (z₂ x) (z₄ x)) =
    ∫x in (0:ℝ)..L,reducedForm (k x) (k₁ x) (z x) (z₁ x) (z₂ x) := by
  rw [integrated_square 0 k k₁ k₂ z z₁ z₂ z₃ z₄ L hk hk₁ hz hz₁ hz₂ hz₃ ck₂ cz₄ pk pk₁ pz pz₁ pz₂ pz₃]
  let A := fun x => squareForm 0 (k x) (k₁ x) (k₂ x) (z x) (z₁ x) (z₂ x)
  let B := fun x => reducedForm (k x) (k₁ x) (z x) (z₁ x) (z₂ x)
  let F := fun x => (-(7:ℝ)/2)*(k x*k₁ x*z x^2)
  have deriv (x : ℝ) : HasDerivAt F (A x-B x) x := by
    apply ((((hk x).mul (hk₁ x)).mul ((hz x).pow 2)).const_mul (-(7:ℝ)/2)).congr_deriv
    dsimp [A,B,squareForm,potential,reducedForm]; ring
  have ck := continuous_iff_continuousAt.mpr fun x=>(hk x).continuousAt
  have cw := continuous_iff_continuousAt.mpr fun x=>(hk₁ x).continuousAt
  have ct := continuous_iff_continuousAt.mpr fun x=>(hz x).continuousAt
  have ct₁ := continuous_iff_continuousAt.mpr fun x=>(hz₁ x).continuousAt
  have ct₂ := continuous_iff_continuousAt.mpr fun x=>(hz₂ x).continuousAt
  have ca : Continuous A := by dsimp [A,squareForm,potential]; fun_prop
  have cb : Continuous B := by dsimp [B,reducedForm]; fun_prop
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=L) (fun x _=>deriv x)
    ((ca.sub cb).intervalIntegrable ..)
  have same : F L=F 0 := by simp [F,pk,pk₁,pz]
  rw [same,sub_self,intervalIntegral.integral_sub (ca.intervalIntegrable ..) (cb.intervalIntegrable ..)] at ft
  exact sub_eq_zero.mp ft

/-- Direct comparison with a reference certificate. The mixed coefficient
can use different amounts of the margins for z and z' (the parameter d). -/
theorem perturbation_with_margin {k w k₀ w₀ a b m d : ℝ} (dp : 0<d)
    (diagonal₁ : (5/2)*(k^2-k₀^2) ≤ a-m*d/2)
    (diagonal₀ : (w^2-w₀^2)/2-(5/4)*(k^4-k₀^4) ≤ b-m/(2*d))
    (cross : |7*(k*w-k₀*w₀)| ≤ m) (z z₁ z₂ : ℝ) :
    reducedForm k w z z₁ z₂ ≤ reducedForm k₀ w₀ z z₁ z₂ + a*z₁^2+b*z^2 := by
  have mp := (abs_nonneg _).trans cross
  have young : |z*z₁| ≤ d*z₁^2/2+z^2/(2*d) := by
    rw [abs_mul]
    apply (mul_le_mul_iff_of_pos_right dp).mp
    field_simp
    nlinarith only [sq_nonneg (|z|-d*|z₁|),sq_abs z,sq_abs z₁,
      congrArg (fun v : ℝ => d^2*v) (sq_abs z₁)]
  have mixed : 7*(k*w-k₀*w₀)*(z*z₁) ≤ m*(d*z₁^2/2+z^2/(2*d)) := calc
    _ ≤ |7*(k*w-k₀*w₀)*(z*z₁)| := le_abs_self _
    _ = |7*(k*w-k₀*w₀)| * |z*z₁| := abs_mul _ _
    _ ≤ _ := mul_le_mul cross young (abs_nonneg _) mp
  have X := mul_le_mul_of_nonneg_right diagonal₁ (sq_nonneg z₁)
  have Y := mul_le_mul_of_nonneg_right diagonal₀ (sq_nonneg z)
  have h := add_le_add (add_le_add X Y) mixed
  calc
    _ = reducedForm k₀ w₀ z z₁ z₂ + ((5/2)*(k^2-k₀^2)*z₁^2 +
        ((w^2-w₀^2)/2-(5/4)*(k^4-k₀^4))*z^2 + 7*(k*w-k₀*w₀)*(z*z₁)) := by
          unfold reducedForm; ring
    _ ≤ reducedForm k₀ w₀ z z₁ z₂ + ((a-m*d/2)*z₁^2 + (b-m/(2*d))*z^2 +
        m*(d*z₁^2/2+z^2/(2*d))) := add_le_add (le_refl _) h
    _ = _ := by field_simp; ring

end MigrationGeometry.NormalJacobi
#print axioms MigrationGeometry.NormalJacobi.integrated_reducedForm
#print axioms MigrationGeometry.NormalJacobi.perturbation_with_margin
