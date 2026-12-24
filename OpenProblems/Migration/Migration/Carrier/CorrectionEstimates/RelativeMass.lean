import Migration.Carrier.CorrectionEstimates.BallCalculus

/-! # Small denominators and the exact finite difference for the mass correction -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace CorrectionEstimates

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {f g h : Solution → Field}
variable {P Q T : Family} {W U : Coefficient}

structure Regime (k J : ℕ) (κ : ℝ) : Prop where
  order : k+55≤J
  pos : 0<κ
  range : admissible κ

def depth (J : ℕ) (κ : ℝ) : Coefficient :=
  fun N m => tick (thickness m J N κ)

def width (J : ℕ) (κ : ℝ) : Coefficient :=
  fun N m => rad (thickness m J N κ)

def massWeight (J : ℕ) (κ : ℝ) : Coefficient :=
  fun N m => densityWeight (thickness m J N κ)

def relativeCos (J : ℕ) (κ : ℝ) : Coefficient :=
  depth J κ / width J κ * spatial cos

structure Geometry (k J : ℕ) (κ : ℝ) : Prop where
  time : Coeff k (-(77/100)) (depth J κ)
  radial : Coeff k 0 (width J κ)
  timeInv : Coeff k (-floorPower κ) (depth J κ)⁻¹
  radialInv : Coeff k (-floorPower κ) (width J κ)⁻¹
  cosine : Coeff k 0 (relativeCos J κ)
  sine : Coeff k 0 (spatial sin / width J κ)
  ratio : Coeff k 0 (width J κ ^ 2 / massWeight J κ)
  normalized : Coeff k 0 (massWeight J κ / width J κ ^ 2)

variable [hk : Fact (2≤k)]

theorem Regime.geometry (z : Regime k J κ) : Geometry k J κ := by
  obtain ⟨X,h,u⟩ := actual_weights hk.out (le_trans (by omega : k+48≤k+55) z.order)
  have w := u.mono fun N n => n κ z.range
  refine ⟨⟨X,h,?_⟩,⟨_,(LogBound.const zero_le_one).add h,?_⟩,⟨X,h,?_⟩,⟨X,h,?_⟩,
    Coeff.mul (a:=0) (W:=depth J κ / width J κ) ⟨X,h,?_⟩ (Coeff.cosine k) (by norm_num),
    ⟨X,h,?_⟩,⟨X,h,?_⟩,⟨_,(h.pow 2).add (h.pow 2),?_⟩⟩
  · exact w.mono fun _ n m g => (n m g).thickness
  · filter_upwards [w] with N n m g
    rw [rpow_zero,mul_one]; exact (n m g).radial
  · filter_upwards [w,eventually_ge_atTop 0] with N n p m g
    rw [rpow_neg p]; exact (n m g).reciprocal
  · filter_upwards [w,eventually_ge_atTop 0] with N n p m g
    rw [rpow_neg p]; exact (n m g).inverse_radius
  · filter_upwards [w] with N n m g
    rw [rpow_zero,mul_one]; exact (n m g).share
  · filter_upwards [w] with N n m g
    rw [rpow_zero,mul_one]; exact (n m g).sine_share
  · filter_upwards [w] with N n m g
    rw [rpow_zero,mul_one]; exact (n m g).mass_ratio
  filter_upwards [w] with N n m g
  rw [rpow_zero,mul_one]; exact (n m g).normalized

end

/-! ## A common small scale and its interaction with the correction radius -/

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {f g h : Solution → Field}
variable {P Q T : Family} {W U : Coefficient}

def tiny (κ : ℝ) := -(κ/4)

abbrev Small (k : ℕ) (κ : ℝ) (P : Family) :=
  Uniform k κ 0 (tiny κ) (-floorPower κ) P

abbrev Remainder (k : ℕ) (κ : ℝ) (ℓ : ℕ) (P : Family) :=
  Uniform k κ ℓ (ballPower κ + tiny κ) (tiny κ) P

theorem tiny_neg (p : 0<κ) : tiny κ < 0 := by unfold tiny; linarith

theorem small_fixed (h : Fixed k 0 (-κ) U) (p : 0<κ) : Small k κ (frozen U) :=
  (h.uniform _ _).mono (by unfold tiny; linarith) le_rfl

theorem small_read (h : Uniform k κ 0 (ballPower κ) 0 P)
    (m : Coeff k (-floorPower κ) W) : Small k κ (frozen W * P) :=
  h.act m (by unfold ballPower tiny; linarith) (by linarith)

variable [hk : Fact (2≤k)]

theorem Small.prod (h : Small k κ P) (g : Small k κ Q) (p : 0<κ) : Small k κ (P*Q) :=
  h.mul g (by linarith [tiny_neg p]) (by linarith [tiny_neg p]) (by linarith [tiny_neg p])

theorem Small.times (h : Small k κ P) (g : Uniform k κ ℓ (ballPower κ) 0 Q)
    (j : ℓ≤2 := by decide) : Remainder k κ ℓ (P*Q) :=
  h.mul g (by linarith) (by linarith) (by unfold ballPower tiny; linarith) j

/-- Returning only the part of a product which is not the unit keeps constants
out of the Fourier algebra. -/
def interaction (P Q : Family) : Family := P+Q+P*Q

theorem Small.pair (h : Small k κ P) (g : Small k κ Q) (p : 0<κ) :
    Small k κ (interaction P Q) :=
  (h.add g).add (h.prod g p)

theorem Small.traced (p : 0<κ) (h : Small k κ P) :
    ∀ᶠ N in atTop, ∀ m : SlowHeat.Band, m.m=count N →
      ∀ x : Solution, ‖x‖≤radius N κ → ∀ t q, |P N m x t q|≤1/4 :=
  h.small (tiny_neg p)

theorem Small.root (h : Small k κ P) (p : 0<κ) : Small k κ (sqrtPart P) :=
  h.sqrt (tiny_neg p)

theorem Small.recip (h : Small k κ P) (p : 0<κ) : Small k κ (invPart P) :=
  h.inv (tiny_neg p)

end

/-! ## Profiles retained after removing the fixed slow input -/

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {f g h : Solution → Field}
variable {P Q T : Family} {W U : Coefficient}

/-- Fields extended to the whole time axis. The subscript w means that the
negative exponential weight was applied before extension. In particular no
division by the extension of the positive exponential is intended. -/
structure Background where
  eps : Coefficient
  cut : Coefficient
  y : Coefficient
  z : Coefficient
  zq : Coefficient
  b : Coefficient
  w : Coefficient
  L : Coefficient
  Lq : Coefficient
  Z : Coefficient
  bw : Coefficient
  zw : Coefficient
  iw : Coefficient
  ew : Coefficient
  pw : Coefficient
  endw : Coefficient

namespace Background
variable (B₀ : Background)

/-- On the pulse, cut is the reciprocal sine. The product mask is then one. -/
def mask := spatial sin * B₀.cut
def localInv (J : ℕ) (κ : ℝ) := B₀.cut * (spatial sin / width J κ)

def relativeSlope (J : ℕ) (κ : ℝ) :=
  (width J κ)⁻¹ * (B₀.L - depth J κ * spatial cos)

def slopeShift (J : ℕ) (κ : ℝ) :=
  B₀.localInv J κ * B₀.z + B₀.relativeSlope J κ

def localSlope := B₀.mask * B₀.L
def localBend := B₀.mask * B₀.Lq
def heightShift (J : ℕ) (κ : ℝ) := B₀.y + B₀.w - depth J κ * spatial sin
def bendShift (J : ℕ) (κ : ℝ) := B₀.Lq + depth J κ * spatial sin

end Background

/-- Orders in (4.9)--(4.13) used in the nonlinear estimates. Constants at time
infinity are allowed in all entries marked Coeff. -/
structure ProfileBounds (k J : ℕ) (κ : ℝ) (p : Background) : Prop where
  eps : Coeff k 0 p.eps
  cut : Coeff k 0 p.cut
  strain : Fixed k 0 (-κ) p.b
  slope : Fixed k 0 (-κ) p.z
  bend : Fixed k 1 (-κ) p.zq
  residual : Fixed k 0 (-(42/100)) (p.relativeSlope J κ)
  height : Coeff k (-κ) (p.heightShift J κ)
  curvature : Coeff k (-κ) (p.bendShift J κ)
  interiorSlope : Coeff k (-1-3*κ) p.localSlope
  interiorBend : Coeff k (-1-3*κ) p.localBend
  harmonic : Coeff k (-(78/100)) p.Z
  weightedB : Fixed k 0 (-κ) p.bw
  weightedZ : Fixed k 0 (-κ) p.zw
  weightedI : Fixed k 1 (-κ) p.iw
  weightedE : Fixed k 1 (-2-κ) p.ew
  weightedP : Fixed k 0 (-2-κ) p.pw
  weightedEnds : Fixed k 0 (-(615/1000)) p.endw
  ends : Fixed k 0 (-(42/100)) ((width J κ)⁻¹ * (p.L-p.Z))

namespace ProfileBounds
variable {p : Background}

theorem cutoff (w : ProfileBounds k J κ p) : Coeff k 0 p.mask :=
  (Coeff.sine k).mul w.cut (by norm_num)

variable [hk : Fact (2≤k)]

theorem localInv (w : ProfileBounds k J κ p) (h : Regime k J κ) :
    Coeff k 0 (p.localInv J κ) := w.cut.mul h.geometry.sine (by norm_num)

theorem shift (w : ProfileBounds k J κ p) (h : Regime k J κ) :
    Fixed k 0 (-κ) (p.slopeShift J κ) :=
  (w.slope.byCoeff (w.localInv h)).add (w.residual.mono (by linarith [h.range.2]))

end ProfileBounds

end

/-! ## Regular variables, relative mass and the reciprocal in (4.14) -/

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {P Q T : Family} {W U : Coefficient}

def rawB (k J : ℕ) (κ : ℝ) :=
  frozen (width J κ)⁻¹ * readField k .density

def rawA (k J : ℕ) (κ : ℝ) :=
  frozen (depth J κ)⁻¹ * readField k .scaled

def rawSlope (k J : ℕ) (κ : ℝ) :=
  frozen (width J κ)⁻¹ * readField k .slope

namespace Background
variable (p : Background) (k J : ℕ) (κ : ℝ)

def strain := frozen p.b + frozen p.eps * rawB k J κ
def offset := frozen p.eps * rawA k J κ
def displacement := frozen (p.slopeShift J κ) + frozen p.eps * rawSlope k J κ

/-- (z²−d²c²)/R² with the constant term cancelled. -/
def squareShift :=
  let U := p.displacement k J κ
  U*U + (2:ℝ) • (frozen (relativeCos J κ) * U)

/-- (z²−d²c²)/M. -/
def relativeSquare :=
  frozen (width J κ ^ 2 / massWeight J κ) * p.squareShift k J κ

def expansion := sqrtPart (p.strain k J κ)
def pulseRoot := sqrtPart (frozen p.b)
def average := (1/2:ℝ) • (p.expansion k J κ + p.pulseRoot)
def denominator := interaction (p.expansion k J κ) (p.relativeSquare k J κ)
def contrast := invPart (p.denominator k J κ)

end Background

variable [hk : Fact (2≤k)]

theorem Regime.rawB_bound (z : Regime k J κ) : Small k κ (rawB k J κ) :=
  small_read (read_bound k κ .density) z.geometry.radialInv

theorem Regime.rawA_bound (z : Regime k J κ) : Small k κ (rawA k J κ) :=
  small_read (read_bound k κ .scaled) z.geometry.timeInv

theorem Regime.rawSlope_bound (z : Regime k J κ) : Small k κ (rawSlope k J κ) :=
  small_read (read_bound k κ .slope) z.geometry.radialInv

namespace ProfileBounds
variable {p : Background} (w : ProfileBounds k J κ p) (h : Regime k J κ)
include w h

theorem strain_bound : Small k κ (p.strain k J κ) :=
  (small_fixed w.strain h.pos).add (h.rawB_bound.byCoeff w.eps)

theorem offset_bound : Small k κ (p.offset k J κ) :=
  h.rawA_bound.byCoeff w.eps

theorem displacement_bound : Small k κ (p.displacement k J κ) :=
  (small_fixed (w.shift h) h.pos).add (h.rawSlope_bound.byCoeff w.eps)

theorem square_bound : Small k κ (p.squareShift k J κ) :=
  let u := w.displacement_bound h
  (u.prod u h.pos).add ((u.byCoeff h.geometry.cosine).smul 2)

theorem relative_bound : Small k κ (p.relativeSquare k J κ) :=
  (w.square_bound h).byCoeff h.geometry.ratio

theorem expansion_bound : Small k κ (p.expansion k J κ) :=
  (w.strain_bound h).root h.pos

theorem pulse_bound : Small k κ p.pulseRoot :=
  (small_fixed w.strain h.pos).root h.pos

theorem average_bound : Small k κ (p.average k J κ) :=
  ((w.expansion_bound h).add (w.pulse_bound h)).smul (1/2)

theorem denominator_bound : Small k κ (p.denominator k J κ) :=
  (w.expansion_bound h).pair (w.relative_bound h) h.pos

theorem contrast_bound : Small k κ (p.contrast k J κ) :=
  (w.denominator_bound h).recip h.pos

end ProfileBounds

end

/-! ## Simultaneous positivity on the entire ball -/

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {P Q T : Family} {W U : Coefficient}

structure Safe (k J : ℕ) (κ N : ℝ) (m : SlowHeat.Band) (p : Background) (x : Solution) : Prop where
  strain : ∀ t q, 1/2 < 1+2*p.strain k J κ N m x t q
  offset : ∀ t q, 1/2 < 1+2*p.offset k J κ N m x t q
  pulse : ∀ t q, 1/2 < 1+2*p.b N m t q
  speed : ∀ t q, 0<1+p.relativeSquare k J κ N m x t q
  denominator : ∀ t q, 0<1+p.denominator k J κ N m x t q
  mean : ∀ t q, 0<1+p.average k J κ N m x t q
  shift : ∀ t q, |p.displacement k J κ N m x t q|≤1/4

theorem safe_half (h : |2*a|≤1/4) : 1/2 < 1+2*a := by linarith [(abs_le.mp h).1]
theorem safe_pos (h : |a|≤1/4) : 0 < 1+a := by linarith [(abs_le.mp h).1]

theorem ProfileBounds.safe [hk : Fact (2≤k)] {p : Background}
    (w : ProfileBounds k J κ p) (h : Regime k J κ) :
    ∀ᶠ N in atTop, ∀ m : SlowHeat.Band, m.m=count N →
      ∀ x : Solution, ‖x‖≤radius N κ → Safe k J κ N m p x := by
  filter_upwards [((w.strain_bound h).smul 2).small (tiny_neg h.pos),((w.offset_bound h).smul 2).small (tiny_neg h.pos),
    ((small_fixed w.strain h.pos).smul 2).small (tiny_neg h.pos),(w.relative_bound h).traced h.pos,
    (w.denominator_bound h).traced h.pos,(w.average_bound h).traced h.pos,
    (w.displacement_bound h).traced h.pos] with N a b c d e u v m g x i
  exact ⟨fun t q => safe_half (by simpa only [frozen,Pi.smul_apply,smul_eq_mul] using a m g x i t q),fun t q => safe_half (by simpa only [frozen,Pi.smul_apply,smul_eq_mul] using b m g x i t q),
    fun t q => safe_half (by simpa only [frozen,Pi.smul_apply,smul_eq_mul] using c m g x i t q),fun t q => safe_pos (d m g x i t q),
    fun t q => safe_pos (e m g x i t q),fun t q => safe_pos (u m g x i t q),v m g x i⟩

end

/-! ## Cancel the positive exponential in the mass variation by a difference of squares -/

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {P Q T : Family} {W U : Coefficient}

namespace Background
variable (p : Background) (k J : ℕ) (κ : ℝ)

/-- ((s²+z²)·2/(D+D_p)−M)/R². -/
def densityFactor :=
  let U := p.squareShift k J κ
  let V := invPart (p.average k J κ)
  U + frozen (massWeight J κ / width J κ ^ 2)*V + U*V

/-- (D_p(z+z₀)−2dc)/R, where z₀ is the slope at zero correction. -/
def slopeFactor :=
  let S := p.displacement k J κ + frozen (p.slopeShift J κ)
  S + (2:ℝ) • (frozen (relativeCos J κ) * p.pulseRoot) + p.pulseRoot*S

def massChange :=
  p.densityFactor k J κ * readField k .density +
    p.slopeFactor k J κ * readField k .slope

end Background

namespace ProfileBounds
variable [hk : Fact (2≤k)] {p : Background} (w : ProfileBounds k J κ p) (h : Regime k J κ)
include w h

theorem density_factor : Small k κ (p.densityFactor k J κ) :=
  let u := w.square_bound h
  let v := (w.average_bound h).recip h.pos
  (u.add (v.byCoeff h.geometry.normalized)).add (u.prod v h.pos)

theorem slope_factor : Small k κ (p.slopeFactor k J κ) :=
  let u := (w.displacement_bound h).add (small_fixed (w.shift h) h.pos)
  let v := w.pulse_bound h
  (u.add ((v.byCoeff h.geometry.cosine).smul 2)).add (v.prod u h.pos)

theorem mass_change : Remainder k κ 0 (p.massChange k J κ) :=
  ((w.density_factor h).times (read_bound k κ .density)).add
    ((w.slope_factor h).times (read_bound k κ .slope))

end ProfileBounds

theorem read_origin (k : ℕ) (i : SpectralData.Part) (m : SlowHeat.Band) [w : Valid k N] :
    readField k i N m 0=0 :=
  field_zero i

theorem zero_mass (k J : ℕ) (κ : ℝ) (m : SlowHeat.Band) (p : Background) [w : Valid k N] :
    p.massChange k J κ N m 0=0 := by
  simp only [Background.massChange,Pi.add_apply,Pi.mul_apply,read_origin,mul_zero,add_zero]

end


/-! ## Finite mass variation, with no derivative or division by the time cutoff -/

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {P Q T : Family} {W U : Coefficient}

theorem mass_difference {s c d z z₀ ε B Y D Dp M : ℝ}
    (e : z=z₀+ε*Y) (p : D+Dp≠0) (h : D^2-Dp^2=2*ε*B) :
    D*(s^2+z^2)-Dp*(s^2+z₀^2) =
      ε*(M*B+2*d*c*Y+((s^2+z^2)*(2/(D+Dp))-M)*B+(Dp*(z+z₀)-2*d*c)*Y) := by
  have i : D-Dp=ε*B*(2/(D+Dp)) := by
    field_simp
    linarith
  calc
    _ = (D-Dp)*(s^2+z^2)+Dp*(z+z₀)*(z-z₀) := by ring
    _ = _ := by rw [i,show z-z₀=ε*Y by linarith]; ring

end

end CorrectionEstimates

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Regime.geometry
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.small_read
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Small.times
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Small.prod
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Small.pair
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Small.traced
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.localInv
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.shift
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Regime.rawB_bound
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.strain_bound
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.offset_bound
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.displacement_bound
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.contrast_bound
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.safe
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.density_factor
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.slope_factor
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.mass_change
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.zero_mass
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.mass_difference
