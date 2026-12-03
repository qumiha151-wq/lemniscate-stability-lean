import Migration.BiharmonicInterpolation

noncomputable section
open MeasureTheory AddCircle
namespace MigrationGeometry.BiharmonicCircle

def derivSymbol (m : ℕ) (t : ℝ) (n : ℤ) : ℂ :=
  (Complex.I*(n:ℂ))^m*(Real.exp (-t*(n:ℝ)^4):ℝ)

private theorem derivSymbol_sq (m : ℕ) (t : ℝ) (n : ℤ) :
    ‖derivSymbol m t n‖^2=|(n:ℝ)|^(2*m)*Real.exp (-(2*t)*(n:ℝ)^4) := by
  change ‖(Complex.I*((n:ℝ):ℂ))^m*((Real.exp (-t*(n:ℝ)^4):ℝ):ℂ)‖^2=_
  simp only [norm_mul,norm_pow,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),mul_pow,←pow_mul]
  rw [show m*2=2*m by omega,show Real.exp (-t*(n:ℝ)^4)^2=Real.exp (-(2*t)*(n:ℝ)^4) by
    rw [sq,←Real.exp_add]; congr 1; ring]
  simp

theorem trace_summable (m : ℕ) {t : ℝ} (ht : 0<t) :
    Summable (fun n : ℤ=>‖derivSymbol m t n‖^2) := by
  have leg : Summable (fun k : ℕ=>(k:ℝ)^(2*m)*Real.exp (-(2*t)*(k:ℝ)^4)) := by
    apply (Real.summable_pow_mul_exp_neg_nat_mul (2*m) (by positivity : 0<2*t)).of_nonneg_of_le
    · intro k; positivity
    · intro k
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonpos_left _ (by linarith)
      exact_mod_cast (Nat.le_self_pow (by decide : 4≠0) k)
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · simpa [derivSymbol_sq] using leg
  · have even (x : ℝ) : (-x)^4=x^4 := by ring
    simpa [derivSymbol_sq,even] using leg

def multiplierVector (m : ℕ) {t : ℝ} (ht : 0<t) : lp (fun _ : ℤ=>ℂ) 2 :=
  ⟨derivSymbol m t,memℓp_gen (by simpa using trace_summable m ht)⟩

variable {P : ℝ} [hp : Fact (0<P)]

/-- For any square-summable multiplier the Fourier series converges in the
uniform norm, and its norm is bounded by the normalized L² norm of the datum. -/
theorem uniform_multiplier (a : lp (fun _ : ℤ=>ℂ) 2) (f : CircleL2 P) :
    ∃g : C(AddCircle P,ℂ), HasSum (fun n : ℤ=>(a n*fourierCoeff f n) • fourier n) g ∧
      ‖g‖≤‖a‖*‖f‖ := by
  have H:=lp.tsum_mul_le_mul_norm (by simpa using Real.HolderConjugate.two_two) a (fourierBasis.repr f)
  let terms := fun n : ℤ=>(a n*fourierCoeff f n) • (fourier n : C(AddCircle P,ℂ))
  have eqn (n : ℤ) : ‖terms n‖=‖a n‖*‖fourierBasis.repr f n‖ := by
    simp [terms,norm_smul,fourier_norm,fourierBasis_repr]
  have absSum : Summable (fun n=>‖terms n‖) := by simpa only [eqn] using H.1
  refine ⟨∑' n, terms n,absSum.of_norm.hasSum,?_⟩
  have bound:=norm_tsum_le_tsum_norm absSum
  simp only [eqn] at bound
  exact bound.trans (by simpa only [LinearIsometryEquiv.norm_map] using H.2)

/-- In the period-2π angle, all spatial derivatives of the biharmonic heat
evolution are represented by uniformly convergent Fourier series. -/
theorem angular_heat_derivatives (m : ℕ) {t : ℝ} (ht : 0<t)
    [Fact (0<2*Real.pi)] (f : CircleL2 (2*Real.pi)) :
    ∃g : C(AddCircle (2*Real.pi),ℂ),
      HasSum (fun n : ℤ=>(derivSymbol m t n*fourierCoeff f n) • fourier n) g ∧
      ‖g‖≤‖multiplierVector m ht‖*‖f‖ := uniform_multiplier (multiplierVector m ht) f

end MigrationGeometry.BiharmonicCircle
#print axioms MigrationGeometry.BiharmonicCircle.angular_heat_derivatives
