import Migration.QuarterPhysicalResidual

/-! Finite Laurent series in the Chebyshev phase and the spatial angle.
The spatial primitive is normalized separately on every time row. -/

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.Laurent
open PhysicalModes
set_option maxHeartbeats 800000

abbrev Series := (ℤ × ℤ) →₀ ℂ

def value (p : Series) (u x : ℝ) : ℂ :=
  p.sum fun k z => z * Field.wave k.1 u * Field.wave k.2 x

def twist (σ : ℤ → ℂ) (p : Series) : Series :=
  p.sum fun k z => Finsupp.single k (σ k.2 * z)

def scale (a : ℂ) (p : Series) : Series := twist (fun _ => a) p

def dx (p : Series) : Series := twist (fun n => Complex.I*(n:ℂ)) p

def primitive (p : Series) : Series := twist primitiveSymbol p

def convolve (p q : Series) : Series :=
  p.sum fun k z => q.sum fun l w => Finsupp.single (k+l) (z*w)

@[simp] theorem value_zero (u x : ℝ) : value 0 u x=0 := by simp [value]

@[simp] theorem value_single (j n : ℤ) (z : ℂ) (u x : ℝ) :
    value (Finsupp.single (j,n) z) u x=z*Field.wave j u*Field.wave n x := by
  unfold value
  rw [Finsupp.sum_single_index (by simp)]

@[simp] theorem value_add (p q : Series) (u x : ℝ) :
    value (p+q) u x=value p u x+value q u x := by
  unfold value
  exact Finsupp.sum_add_index' (by simp) (by simp [add_mul])

@[simp] theorem value_sub (p q : Series) (u x : ℝ) :
    value (p-q) u x=value p u x-value q u x := by
  unfold value
  exact Finsupp.sum_sub_index (by simp [sub_mul])

theorem value_twist (σ : ℤ → ℂ) (p : Series) (u x : ℝ) :
    value (twist σ p) u x =
      p.sum fun k z => σ k.2 * z * Field.wave k.1 u * Field.wave k.2 x := by
  unfold value twist
  rw [Finsupp.sum_sum_index (by simp) (by simp [add_mul])]
  apply Finsupp.sum_congr
  intro k _
  rw [Finsupp.sum_single_index (by simp)]

@[simp] theorem value_scale (a : ℂ) (p : Series) (u x : ℝ) :
    value (scale a p) u x = a*value p u x := by
  rw [scale,value_twist,value,Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro _ _
  ring

@[simp] theorem value_convolve (p q : Series) (u x : ℝ) :
    value (convolve p q) u x=value p u x*value q u x := by
  unfold value convolve
  rw [Finsupp.sum_sum_index (by simp) (by simp [add_mul]),Finsupp.sum_mul]
  apply Finsupp.sum_congr
  intro k _
  rw [Finsupp.sum_sum_index (by simp) (by simp [add_mul]),Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro l _
  rw [Finsupp.sum_single_index (by simp), Prod.fst_add, Prod.snd_add,
    Field.wave_add, Field.wave_add]
  ring

theorem value_dx (p : Series) (u x : ℝ) :
    HasDerivAt (value p u) (value (dx p) u x) x := by
  rw [dx,value_twist]
  unfold value Finsupp.sum
  apply HasDerivAt.fun_sum (A:=fun k y => p k * Field.wave k.1 u * Field.wave k.2 y)
  intro k _
  apply ((Field.wave_hasDerivAt k.2 x).const_mul (p k * Field.wave k.1 u)).congr_deriv
  ring

theorem value_cont (p : Series) (u : ℝ) : Continuous (value p u) :=
  continuous_iff_continuousAt.mpr fun x => (value_dx p u x).continuousAt

theorem value_periodic (p : Series) (u : ℝ) :
    Function.Periodic (value p u) Field.period := by
  intro x
  unfold value
  apply Finsupp.sum_congr
  intro k _
  simp only [←Field.fourier_wave,AddCircle.coe_add_period]

private theorem coeff_add (n : ℤ) {f g : ℝ → ℂ} (cf : Continuous f) (cg : Continuous g) :
    coeff (fun x => f x + g x) n=coeff f n+coeff g n := by
  change fourierCoeffOn Field.period_pos _ _ = fourierCoeffOn Field.period_pos _ _ +
    fourierCoeffOn Field.period_pos _ _
  simp only [Field.coeff_integral,mul_add]
  have w : Continuous (Field.wave (-n)) := by unfold Field.wave; fun_prop
  rw [intervalIntegral.integral_add (f:=fun x => Field.wave (-n) x*f x)
    (g:=fun x => Field.wave (-n) x*g x)
    ((w.mul cf).intervalIntegrable ..) ((w.mul cg).intervalIntegrable ..),smul_add]

theorem coeff_value (p : Series) (u : ℝ) (n : ℤ) :
    coeff (value p u) n =
      p.sum fun k z => if n=k.2 then z * Field.wave k.1 u else 0 := by
  induction p using Finsupp.induction with
  | zero =>
    change fourierCoeffOn Field.period_pos _ _ = _
    simp [Field.coeff_integral]
  | single_add k z p _ _ ih =>
    obtain ⟨j,m⟩ := k
    rw [show value (Finsupp.single (j,m) z+p) u =
      (fun x => value (Finsupp.single (j,m) z) u x + value p u x) from
      funext (value_add _ _ _), coeff_add _ (value_cont _ _) (value_cont _ _),ih]
    rw [Finsupp.sum_add_index' (by simp) (by intro i a b; split <;> simp [add_mul]),
      Finsupp.sum_single_index (by simp)]
    congr 1
    change fourierCoeffOn Field.period_pos _ _ = _
    rw [show value (Finsupp.single (j,m) z) u =
      (fun x => z*Field.wave j u*Field.wave m x) from funext (value_single _ _ _ _),
      fourierCoeffOn.const_mul,Field.coeff_wave]
    by_cases e : n=m
    · simp [e]
    · simp [e]

theorem coeff_twist (σ : ℤ → ℂ) (p : Series) (u : ℝ) (n : ℤ) :
    coeff (value (twist σ p) u) n=σ n*coeff (value p u) n := by
  rw [coeff_value,coeff_value,twist,Finsupp.sum_sum_index (by simp)
    (by intro k z w; split <;> simp [add_mul]),Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro k _
  rw [Finsupp.sum_single_index (by simp)]
  by_cases e : n=k.2 <;> simp [e,mul_assoc]

theorem value_primitive {h : ℝ} (a : Spectrum h) (t : Icc (0:ℝ) h)
    (p : Series) (u : ℝ) (same : value p u = Field.field a t) :
    value (primitive p) u = Field.field (Field.primitive a) t := by
  apply Field.field_of_coeff _ _ _ (value_cont _ _) (value_periodic _ _)
  intro n
  change primitiveSymbol n*a n t=coeff (value (primitive p) u) n
  rw [primitive,coeff_twist,same]
  exact congrArg (fun z => primitiveSymbol n*z) (Field.coeff_field a t n).symm

end MigrationGeometry.RestartDuhamel.Laurent
#print axioms MigrationGeometry.RestartDuhamel.Laurent.value_convolve
#print axioms MigrationGeometry.RestartDuhamel.Laurent.value_primitive
