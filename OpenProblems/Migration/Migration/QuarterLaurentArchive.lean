import Migration.QuarterLaurent

/-! Exact finite Laurent data for the archived spatial angle and its native
time derivative, including at both endpoints of the Chebyshev clock. -/

noncomputable section
open Set
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel Laurent
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxHeartbeats 800000

def harmonic (j : ℕ) : Series :=
  Finsupp.single ((j:ℤ),0) (1/2) + Finsupp.single (-(j:ℤ),0) (1/2)

def spatialPair (a : Raw) : Series :=
  if a.space = 0 then Finsupp.single (0,0) (a.re:ℂ)
  else Finsupp.single (0,(a.space:ℤ)) ((a.re:ℂ)+a.im*Complex.I) +
       Finsupp.single (0,-(a.space:ℤ)) ((a.re:ℂ)-a.im*Complex.I)

private theorem wave_nat (k : ℕ) (x : ℝ) :
    Field.wave (k:ℤ) x = (Real.cos ((k:ℝ)*x):ℂ) + Real.sin ((k:ℝ)*x)*Complex.I := by
  rw [Field.wave,Complex.exp_mul_I,Int.cast_natCast,Complex.ofReal_cos,Complex.ofReal_sin]

private theorem wave_neg_nat (k : ℕ) (x : ℝ) :
    Field.wave (-(k:ℤ)) x = (Real.cos ((k:ℝ)*x):ℂ) - Real.sin ((k:ℝ)*x)*Complex.I := by
  rw [Field.wave,Complex.exp_mul_I,Int.cast_neg,Int.cast_natCast,neg_mul,
    Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_cos,Complex.ofReal_sin]
  ring

private theorem wave_zero (x : ℝ) : Field.wave 0 x = 1 := by simp [Field.wave]

theorem value_harmonic (j : ℕ) (u x : ℝ) :
    value (harmonic j) u x = (Real.cos ((j:ℝ)*u):ℂ) := by
  simp only [harmonic,value_add,value_single,wave_zero,wave_nat,wave_neg_nat]
  ring

theorem value_spatialPair (a : Raw) (u x : ℝ) :
    value (spatialPair a) u x = (a.derivativeTerm 0 0 x:ℂ) := by
  by_cases e : a.space=0
  · simp [spatialPair,e,wave_zero,Raw.derivativeTerm,realPart,rotatePair]
  · simp only [spatialPair,e,if_false,value_add,value_single,wave_zero,
      wave_nat,wave_neg_nat,Raw.derivativeTerm,realPart,mul_zero,Real.cos_zero,pow_zero]
    change _ = Complex.ofReal ((2:ℝ)*1*1*((a.re:ℝ)*Real.cos ((a.space:ℝ)*x)-
      (a.im:ℝ)*Real.sin ((a.space:ℝ)*x)))
    push_cast
    linear_combination 2*(a.im:ℂ)*Complex.sin ((a.space:ℂ)*x)*Complex.I_sq

/-- Differentiate the Chebyshev recurrence before evaluating at the time
phase. No reciprocal sine appears. -/
def rateHarmonic : ℕ → Series
  | 0 => 0
  | 1 => Finsupp.single (0,0) (2/(firstWidth:ℂ))
  | n+2 => scale (4/(firstWidth:ℂ)) (harmonic (n+1)) +
      scale 2 (convolve (harmonic 1) (rateHarmonic (n+1))) - rateHarmonic n

private theorem derivative_step (n : ℕ) (t : ℝ) :
    deriv (clockPolynomial (n+2)) t =
      4/firstWidth*clockPolynomial (n+1) t +
      2*clockPolynomial 1 t*deriv (clockPolynomial (n+1)) t - deriv (clockPolynomial n) t := by
  have dx : HasDerivAt (fun s : ℝ => 2*(2*s/firstWidth-1)) (4/firstWidth) t := by
    apply (((((hasDerivAt_id t).const_mul 2).div_const firstWidth).sub_const 1).const_mul 2).congr_deriv
    ring
  have d := ((clockPolynomial_smooth n).differentiable one_ne_zero t).hasDerivAt
  have ds := ((clockPolynomial_smooth (n+1)).differentiable one_ne_zero t).hasDerivAt
  have r := ((dx.mul ds).sub d).deriv
  rw [clockPolynomial]
  exact r

theorem value_rateHarmonic (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 firstWidth) (x : ℝ) :
    value (rateHarmonic j) (timePhase t) x = Complex.ofReal (deriv (clockPolynomial j) t) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [rateHarmonic,clockPolynomial]
  | one =>
    have d : HasDerivAt (clockPolynomial 1) (2/firstWidth) t := by
      rw [clockPolynomial]
      apply ((((hasDerivAt_id t).const_mul 2).div_const firstWidth).sub_const 1).congr_deriv
      ring
    rw [rateHarmonic,value_single,wave_zero,wave_zero,d.deriv]
    push_cast
    ring
  | more n hn hs =>
    rw [rateHarmonic,value_sub,value_add,value_scale,value_scale,value_convolve,hn,hs,
      value_harmonic,value_harmonic,←clockPolynomial_eq _ ht,←clockPolynomial_eq _ ht,
      derivative_step]
    push_cast
    ring

def joint (T : ℕ → Series) (l : List Raw) (den : ℕ) : Series :=
  scale (1/(den:ℂ)) (l.map fun a => convolve (T a.time) (spatialPair a)).sum

private theorem raw_value (T : ℕ → Series) (l : List Raw) (u x : ℝ) :
    value (l.map fun a => convolve (T a.time) (spatialPair a)).sum u x =
      (l.map fun a => value (T a.time) u x * (a.derivativeTerm 0 0 x:ℂ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,value_add,value_convolve,value_spatialPair,ih]

private theorem sum_cast (l : List Raw) (f : Raw → ℝ) :
    (l.map fun a => (f a:ℂ)).sum = Complex.ofReal (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,Complex.ofReal_add]

theorem value_joint (l : List Raw) (den : ℕ) (u x : ℝ) :
    value (joint harmonic l den) u x = (spatialField l den 0 u 1 x:ℂ) := by
  have term (a : Raw) : value (harmonic a.time) u x * (a.derivativeTerm 0 0 x:ℂ) =
      (a.derivativeTerm 0 u x:ℂ) := by
    rw [value_harmonic,←Complex.ofReal_mul]
    simp only [Raw.derivativeTerm,mul_zero,Real.cos_zero]
    ring
  rw [joint,value_scale,raw_value]
  simp only [term,spatialField,one_pow,one_mul]
  rw [sum_cast l (fun a => a.derivativeTerm 0 u x)]
  push_cast
  ring

theorem value_jointRate (l : List Raw) (den : ℕ) {t : ℝ} (ht : t ∈ Icc 0 firstWidth) (x : ℝ) :
    value (joint rateHarmonic l den) (timePhase t) x = (rawRate l den t x:ℂ) := by
  have term (a : Raw) : value (rateHarmonic a.time) (timePhase t) x *
      (a.derivativeTerm 0 0 x:ℂ) = (rateTerm a t x:ℂ) := by
    rw [value_rateHarmonic _ ht,←Complex.ofReal_mul,rateTerm]
  rw [joint,value_scale,raw_value]
  simp only [term,rawRate]
  rw [sum_cast l (fun a => rateTerm a t x)]
  push_cast
  ring

def archiveSeries : Series := joint harmonic angle (2^57)
def archiveRateSeries : Series := joint rateHarmonic angle (2^57)

theorem value_archiveSeries (t x : ℝ) :
    value archiveSeries (timePhase t) x + (Real.pi:ℂ) = archive t x := by
  rw [archiveSeries,value_joint,archive,Complex.ofReal_add]

theorem value_archiveRateSeries {t : ℝ} (ht : t ∈ Icc 0 firstWidth) (x : ℝ) :
    value archiveRateSeries (timePhase t) x = archiveRate t x :=
  value_jointRate _ _ ht x

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.value_archiveSeries
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.value_archiveRateSeries
