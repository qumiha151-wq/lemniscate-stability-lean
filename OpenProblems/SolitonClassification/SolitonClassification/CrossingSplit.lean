import SolitonClassification.PeriodShear

noncomputable section
namespace ClosedSimilarity.SlowStress

/-- Coefficient of the second longitudinal displacement. The common
positive weight w^(-3/2) is suppressed. U is the unit curvature oscillator,
v its derivative, r the zero-mean primitive of u minus its mean. -/
def longitudinal (x y r U v : ℝ) : ℝ :=
  let u := U^2/2
  let G := U*v
  let J := U^3
  let L := x*v + y*u
  let W := -x*G/3-y*J/6
  let P := -x*J/6+y*G/3
  (-u)*W/2 + v*P - u*U*L/2 - x*r/3 + y*U/3

/-- Half-period translation negates U and v. Only this term changes sign. -/
theorem longitudinal_half (x y r U v : ℝ) (energy : v^2+U^4/4=1) :
    (longitudinal x y r U v - longitudinal x y r (-U) (-v))/2 =
       2*y*U*v^2/3 := by
  unfold longitudinal
  dsimp only
  linear_combination -y*U/3 * energy

/-- Exact primitive for the half-period odd coefficient, using the lifted
angle θ of the tangent relative to the stress direction. -/
theorem longitudinal_primitive (x y : ℝ) (r U v θ : ℝ → ℝ) (s : ℝ)
    (dU : HasDerivAt U (v s) s) (dv : HasDerivAt v (-(U s)^3/2) s)
    (dt : HasDerivAt θ (U s) s) (energy : (v s)^2+(U s)^4/4=1) :
    HasDerivAt (fun t => y/3*(θ t + U t^2/2*v t))
      ((longitudinal x y (r s) (U s) (v s) -
        longitudinal x y (r s) (-(U s)) (-(v s)))/2) s := by
  rw [longitudinal_half _ _ _ _ _ energy]
  apply ((dt.add (((dU.pow 2).div_const 2).mul dv)).const_mul (y/3)).congr_deriv
  norm_num
  linear_combination -y*U s/3 * energy

/-- The half-cycle change at two opposite zeros is nonzero. The sign
σ = ±1 records which zero is used as the starting endpoint. -/
theorem longitudinal_integral (x y : ℝ) (r U v θ : ℝ → ℝ)
    (dU : ∀ s, HasDerivAt U (v s) s) (dv : ∀ s, HasDerivAt v (-(U s)^3/2) s)
    (dt : ∀ s, HasDerivAt θ (U s) s) (energy : ∀ s, (v s)^2+(U s)^4/4=1)
    (a b σ : ℝ) (ua : U a = 0) (ub : U b = 0)
    (turn : θ b - θ a = σ * Real.pi) (sign : σ ≠ 0) (yn : y ≠ 0) :
    let I := ∫ s in a..b, (longitudinal x y (r s) (U s) (v s) -
        longitudinal x y (r s) (-(U s)) (-(v s)))/2
    I = σ * Real.pi * y / 3 ∧ I ≠ 0 := by
  intro I
  have integ : IntervalIntegrable (fun s =>
      (longitudinal x y (r s) (U s) (v s) -
        longitudinal x y (r s) (-(U s)) (-(v s)))/2) MeasureTheory.volume a b := by
    simp_rw [fun s => longitudinal_half x y (r s) (U s) (v s) (energy s)]
    have cu : Continuous U := continuous_iff_continuousAt.mpr fun s => (dU s).continuousAt
    have cv : Continuous v := continuous_iff_continuousAt.mpr fun s => (dv s).continuousAt
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have e : I = σ * Real.pi * y / 3 := by
    unfold I
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => longitudinal_primitive x y r U v θ s (dU s) (dv s) (dt s) (energy s)) integ]
    rw [ua,ub,←turn]
    ring
  exact ⟨e,e.symm ▸ div_ne_zero (mul_ne_zero (mul_ne_zero sign Real.pi_pos.ne') yn)
    (by norm_num)⟩

end ClosedSimilarity.SlowStress
#print axioms ClosedSimilarity.SlowStress.longitudinal_integral
