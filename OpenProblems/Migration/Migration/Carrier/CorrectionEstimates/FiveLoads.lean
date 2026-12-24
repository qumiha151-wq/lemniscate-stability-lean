import Migration.Carrier.CorrectionEstimates.RelativeMass

/-! # All five height, flux and mass bounds from the background profiles -/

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
variable {P Q T : Family} {W U : Coefficient}

def startPower (κ : ℝ) := -1-4*κ

def scalarRoot (W : Coefficient) : Coefficient := fun N m => root (W N m)
def scalarInv (W : Coefficient) : Coefficient := fun N m => recip (W N m)

namespace Background
variable (p : Background)

/-- The factor multiplying the weighted density to produce (D_p−1)/ε. -/
def rootRatio : Coefficient := 1 + scalarInv ((1/2:ℝ) • scalarRoot p.b)

def startHeight :=
  (2:ℝ) • ((spatial cos * p.cut) * (p.localSlope * p.bw) - p.localBend * p.bw) - p.ew

def centerMass :=
  (2:ℝ) • ((1+scalarRoot p.b) * (p.localSlope * p.zw)) +
    p.rootRatio * (p.localSlope * (p.localSlope * p.bw)) - p.pw

def endMass (J : ℕ) (κ : ℝ) :=
  (2:ℝ) • (p.Z * ((width J κ)⁻¹ * p.endw)) +
    ((width J κ)⁻¹ * (p.L-p.Z)) * p.endw

def startMass (J : ℕ) (κ : ℝ) :=
  p.localInv J κ * p.centerMass + p.endMass J κ

/-- The weighted and unweighted end slopes both use the quotient estimate
in (4.10). The weighted version is needed in the cross term with Z. -/
def EndEstimate (k J : ℕ) (κ : ℝ) : Prop :=
  Fixed k 0 (-(42/100)) ((width J κ)⁻¹ * p.endw)

end Background

namespace ProfileBounds
variable [hk : Fact (2≤k)] {p : Background} (w : ProfileBounds k J κ p) (h : Regime k J κ)
include w h

theorem pulse_unit : Coeff k 0 (1+scalarRoot p.b) :=
  (Coeff.one k).add ((w.strain.sqrt (neg_lt_zero.mpr h.pos)).coeff.mono (by linarith [h.pos]))

theorem root_ratio : Coeff k 0 p.rootRatio :=
  let i := neg_lt_zero.mpr h.pos
  (Coeff.one k).add ((((w.strain.sqrt i).smul (1/2)).inv i).coeff.mono i.le)

omit hk in
theorem start_height : Fixed k 1 (startPower κ) p.startHeight := by
  have i : -1-3*κ + -κ ≤ startPower κ := by unfold startPower; linarith
  have j : -2-κ ≤ startPower κ := by unfold startPower; linarith [h.range.2]
  have m := (Coeff.cosine k).mul w.cut (by norm_num : 0+0≤(0:ℝ))
  exact ((((w.weightedB.act w.interiorSlope i).byCoeff m).sub
    (w.weightedB.act w.interiorBend i)).smul 2).lift 1 |>.sub (w.weightedE.mono j)

theorem center_mass : Fixed k 0 (startPower κ) p.centerMass := by
  have i : -1-3*κ + -κ ≤ startPower κ := by unfold startPower; linarith
  have j : -2-κ ≤ startPower κ := by unfold startPower; linarith [h.range.2]
  have z := ((w.weightedZ.act w.interiorSlope i).byCoeff (w.pulse_unit h)).smul 2
  have m := w.interiorSlope.mono (by linarith [h.pos] : -1-3*κ≤0)
  have a := ((w.weightedB.act w.interiorSlope i).byCoeff m).byCoeff (w.root_ratio h)
  exact (z.add a).sub (w.weightedP.mono j)

theorem start_mass (e : p.EndEstimate k J κ) :
    Fixed k 0 (startPower κ) (p.startMass J κ) := by
  have u := h.range.2
  have a := (Fixed.act e w.harmonic (c:=startPower κ) (by unfold startPower; linarith)).smul 2
  have b := w.ends.mul w.weightedEnds (c:=startPower κ) (by unfold startPower; linarith)
  exact ((w.center_mass h).byCoeff (w.localInv h)).add (a.add b)

end ProfileBounds

end

/-! ## The two actual summands of the height variation -/

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {P Q T : Family} {W U : Coefficient}

namespace Background
variable (p : Background) (k J : ℕ) (κ : ℝ)

/-- The low-order part is divided by R when reconstructing G. -/
def heightLow :=
  frozen (spatial cos) * (p.displacement k J κ * readField k (.quotient false)) -
  frozen (p.bendShift J κ) * readField k .density -
  p.strain k J κ * readField k (.second false)

def heightHigh :=
  frozen (spatial cos) * (p.displacement k J κ * readField k (.quotient true)) -
  frozen p.zq * (frozen (p.localInv J κ) * readField k .density) -
  frozen (p.heightShift J κ) * readField k .turn +
  frozen (spatial cos * p.cut * p.b) * readField k .slope -
  p.strain k J κ * readField k (.second true) -
  frozen p.eps * (readField k .height * readField k .turn)

def gLow := (2:ℝ) • p.heightLow k J κ
def gHigh := frozen p.startHeight + (2:ℝ) • p.heightHigh k J κ

end Background

variable [hk : Fact (2≤k)]

omit hk in
theorem linear_small (p : Uniform k κ ℓ (ballPower κ) 0 P)
    (m : Coeff k (-κ) W) (v : 0<κ) (j : ℓ≤2 := by decide) :
    Remainder k κ ℓ (frozen W*P) :=
  p.act m (by unfold tiny; linarith) (by unfold tiny; linarith) j

namespace ProfileBounds
variable {p : Background} (w : ProfileBounds k J κ p) (h : Regime k J κ)
include w h

theorem height_low : Remainder k κ 0 (p.gLow k J κ) :=
  let i := (w.displacement_bound h).times (read_bound k κ (.quotient false))
  let j := linear_small (read_bound k κ .density) w.curvature h.pos
  let u := (w.strain_bound h).times (read_bound k κ (.second false))
  (((i.byCoeff (Coeff.cosine k)).sub j).sub u).smul 2

theorem height_high : Remainder k κ 1 ((2:ℝ) • p.heightHigh k J κ) := by
  have i := (w.displacement_bound h).times (read_bound k κ (.quotient true))
  have f := i.byCoeff (Coeff.cosine k)
  have g := (read_bound k κ .density).byCoeff (w.localInv h)
  have l := g.mul (w.bend.uniform κ (-κ)) (u:=ballPower κ+tiny κ) (v:=tiny κ)
    (by unfold tiny; linarith [h.pos])
    (by unfold ballPower floorPower tiny; linarith [h.pos]) (by unfold tiny; linarith [h.pos])
  rw [mul_comm] at l
  have j := linear_small (read_bound k κ .turn) w.height h.pos
  have e := ((Coeff.cosine k).mul w.cut (c:=0) (by norm_num)).mul w.strain.coeff
    (c:= -κ) (by linarith)
  have a := (linear_small (read_bound k κ .slope) e h.pos).lift 1
  have u := (w.strain_bound h).times (read_bound k κ (.second true))
  have v : Small k κ (readField k .height) :=
    (read_bound k κ .height).mono (by unfold ballPower floorPower tiny; linarith [h.pos])
      (by unfold floorPower; linarith [h.pos])
  have z := (v.times (read_bound k κ .turn)).byCoeff w.eps
  exact (((((f.sub l).sub j).add a).sub u).sub z).smul 2

end ProfileBounds

end

/-! ## Height and mass on the whole ball have the target initial power -/

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {P Q T : Family} {W U : Coefficient}

/-- A term small enough even at zero correction, with the Lipschitz power
required for the closed ball. -/
abbrev Load (k : ℕ) (κ : ℝ) (ℓ : ℕ) (P : Family) :=
  Uniform k κ ℓ (startPower κ) (tiny κ) P

theorem Remainder.load (h : Remainder k κ ℓ P) : Load k κ ℓ P :=
  h.mono (by unfold ballPower floorPower tiny startPower; linarith) le_rfl

theorem Fixed.load (h : Fixed k ℓ (startPower κ) W) :
    Load k κ ℓ (frozen W) := h.uniform κ _

theorem Load.unit [hk : Fact (2≤k)] (z : Load k κ ℓ P) (u : Small k κ Q)
    (p : 0<κ) (j : ℓ≤2 := by decide) : Load k κ ℓ ((1+Q)*P) := by
  rw [add_mul,one_mul]
  exact z.add (u.mul z (by linarith [tiny_neg p]) (by linarith [tiny_neg p])
    (by unfold floorPower startPower tiny; linarith) j)

def Background.pLoad (p : Background) (k J : ℕ) (κ : ℝ) :=
  frozen (p.startMass J κ) + p.massChange k J κ

namespace ProfileBounds

variable [hk : Fact (2≤k)] {p : Background} (w : ProfileBounds k J κ p) (h : Regime k J κ)
include w h

theorem height_load : Load k κ 0 (p.gLow k J κ) ∧ Load k κ 1 (p.gHigh k J κ) :=
  ⟨(w.height_low h).load,(w.start_height h).load.add (w.height_high h).load⟩

theorem mass_load (e : p.EndEstimate k J κ) : Load k κ 0 (p.pLoad k J κ) :=
  (w.start_mass h e).load.add (w.mass_change h).load

end ProfileBounds

end

/-! ## Localize the pulse before estimating the finite flux difference -/

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {P Q T : Family} {W U : Coefficient}

namespace Background
variable (p : Background) (k J : ℕ) (κ : ℝ)

/-- In the pulse region these are the time-weighted products I_p L and
I_p times the regular slope correction, with the exponential cancelled. -/
def fluxSlope :=
  frozen (p.localSlope * p.iw) +
  frozen p.eps * (readField k .slope * frozen p.iw)

def fluxDensity :=
  frozen p.eps * ((frozen (p.localInv J κ) * readField k .density) * frozen p.iw)

def fluxSquare :=
  let Y := frozen p.eps * readField k .slope
  frozen (p.cut * p.cut) *
    (frozen (p.z+p.z+p.localSlope) * p.fluxSlope k + Y * p.fluxSlope k)

def pulseSquare := (p.cut*p.z) * (p.cut*p.z)

end Background

namespace ProfileBounds
variable [hk : Fact (2≤k)] {p : Background} (w : ProfileBounds k J κ p) (h : Regime k J κ)
include w h

theorem flux_product (g : Uniform k κ 0 (ballPower κ) 0 P) :
    Load k κ 1 (P * frozen p.iw) :=
  g.mul (w.weightedI.uniform κ (-κ)) (by unfold ballPower floorPower startPower; linarith [h.pos])
    (by unfold ballPower floorPower tiny; linarith [h.pos]) (by unfold tiny; linarith [h.pos])

theorem flux_slope : Load k κ 1 (p.fluxSlope k) :=
  let a := w.weightedI.act w.interiorSlope (c:=startPower κ) (by unfold startPower; linarith)
  a.load.add ((w.flux_product h (read_bound k κ .slope)).byCoeff w.eps)

theorem flux_density : Load k κ 1 (p.fluxDensity k J κ) :=
  (w.flux_product h ((read_bound k κ .density).byCoeff (w.localInv h))).byCoeff w.eps

theorem flux_square : Load k κ 1 (p.fluxSquare k) := by
  have y := (read_bound k κ .slope).byCoeff w.eps
  have z := (w.slope.coeff.mono (by linarith [h.pos] : -κ≤0))
  have s := (z.add z).add (w.interiorSlope.mono (by linarith [h.pos]))
  have i := w.flux_slope h
  have m : Load k κ 1 (frozen p.eps * readField k .slope * p.fluxSlope k) :=
    y.mul i (by unfold ballPower floorPower; linarith [h.pos])
      (by unfold ballPower floorPower; linarith [h.pos]) (by unfold startPower tiny; linarith [h.pos])
  exact ((i.byCoeff s).add m).byCoeff (w.cut.mul w.cut (by norm_num))

theorem pulse_square : Small k κ (frozen p.pulseSquare) :=
  let i := small_fixed (w.slope.byCoeff w.cut) h.pos
  i.prod i h.pos

end ProfileBounds

end

/-! ## The five bounds needed by the correction solver -/

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {P Q T : Family} {W U : Coefficient}

namespace Background
variable (p : Background) (k J : ℕ) (κ : ℝ)

/-- C_p−C = C [(D−D_p)/D_p + (D/D_p)(z²−z_p²)/(s²+z_p²)]. The two
weighted products inside this expression are estimated before the remaining
factors are applied. -/
def fluxLoss :=
  let d₁ := (1+invPart (p.average k J κ)) * p.fluxDensity k J κ
  let d₂ := (1+p.expansion k J κ) *
    ((1+invPart (frozen p.pulseSquare)) * p.fluxSquare k)
  frozen (p.localInv J κ) * ((1+p.contrast k J κ) * ((1+invPart p.pulseRoot) * (d₁+d₂)))

def jLow := p.contrast k J κ * readField k (.current false)
def jHigh := p.contrast k J κ * readField k (.current true) - p.fluxLoss k J κ

def loads : Port → Family
  | .g₀ => p.gLow k J κ
  | .g₁ => p.gHigh k J κ
  | .j₀ => p.jLow k J κ
  | .j₁ => p.jHigh k J κ
  | .p => p.pLoad k J κ

def data (N : ℝ) (m : SlowHeat.Band) (x : Solution) : Fields :=
  fun i => p.loads k J κ i N m x

end Background

namespace ProfileBounds
variable [hk : Fact (2≤k)] {p : Background} (w : ProfileBounds k J κ p) (h : Regime k J κ)
include w h

theorem flux_loss : Load k κ 1 (p.fluxLoss k J κ) := by
  have a := (w.flux_density h).unit ((w.average_bound h).recip h.pos) h.pos
  have b := (w.flux_square h).unit ((w.pulse_square h).recip h.pos) h.pos
  have c := a.add (b.unit (w.expansion_bound h) h.pos)
  have d := Load.unit c ((w.pulse_bound h).recip h.pos) h.pos
  exact (d.unit (w.contrast_bound h) h.pos).byCoeff (w.localInv h)

theorem flux_load : Load k κ 0 (p.jLow k J κ) ∧ Load k κ 1 (p.jHigh k J κ) :=
  let z := w.contrast_bound h
  ⟨(z.times (read_bound k κ (.current false))).load,
    (z.times (read_bound k κ (.current true))).load.sub (w.flux_loss h)⟩

theorem all_loads (e : p.EndEstimate k J κ) (i : Port) :
    Load k κ (LowHeight.order i) (p.loads k J κ i) := by
  cases i with
  | g₀ => exact (w.height_load h).1
  | g₁ => exact (w.height_load h).2
  | j₀ => exact (w.flux_load h).1
  | j₁ => exact (w.flux_load h).2
  | p => exact w.mass_load h e

end ProfileBounds

end

/-! ## One logarithmic bound for all five forcing slots -/

section
open TimeFourier TimeAlgebra SpectralData FieldAlgebra
open TimeSynthesis (LogBound upper lower)
open SlowHeat.Parameters RegularCorrection
variable {N κ A B C D K L t q a b c d u v r s : ℝ} {k J j ℓ : ℕ}
variable {X Y : ℝ → ℝ} {x y : Solution} {F G H : Field} {m : SlowHeat.Band}
variable {P Q T : Family} {W U : Coefficient}

theorem log_sum {ι : Type} (s : Finset ι) (Z : ι → ℝ → ℝ) (p : ∀ i, LogBound (Z i)) :
    LogBound (fun N => ∑ i ∈ s, Z i N) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (LogBound.const (le_refl (0:ℝ)))
  | @insert i s f g =>
    simpa only [Finset.sum_insert f] using (p i).add g

def LoadBounds (k J : ℕ) (κ N A : ℝ) (m : SlowHeat.Band) (p : Background) :=
  ∀ i : Port, Estimate k N (LowHeight.order i) (radius N κ)
    (A*initial N κ) (A*variation N κ) (p.loads k J κ i N m)

theorem ProfileBounds.bounded [hk : Fact (2≤k)] {p : Background}
    (w : ProfileBounds k J κ p) (h : Regime k J κ) (e : p.EndEstimate k J κ) :
    ∃ X, LogBound X ∧ ∀ᶠ N in atTop, ∀ m : SlowHeat.Band, m.m=count N →
      LoadBounds k J κ N (X N) m p := by
  choose Z u t using fun i => w.all_loads h e i
  let X : ℝ → ℝ := fun N => ∑ i, Z i N
  have nn := eventually_all.mpr fun i => eventually_nonneg (u i)
  refine ⟨X,log_sum _ Z u,?_⟩
  filter_upwards [eventually_all.mpr t,nn,eventually_gt_atTop 0] with N a b n m g i
  have d : Z i N ≤ X N :=
    Finset.single_le_sum (f:=fun j => Z j N) (fun j _ => b j) (Finset.mem_univ i)
  have u : 0≤X N := (b i).trans d
  refine (a i m g).mono (mul_le_mul_of_nonneg_right d (rpow_pos_of_pos n _).le)
    (mul_le_mul d ?_ (rpow_pos_of_pos n _).le u)
  exact le_add_of_nonneg_left (rpow_pos_of_pos n _).le

end

end CorrectionEstimates

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.start_height
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.center_mass
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.start_mass
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.linear_small
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.height_low
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.height_high
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Remainder.load
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.Load.unit
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.height_load
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.mass_load
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.flux_slope
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.flux_density
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.flux_square
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.pulse_square
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.flux_loss
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.flux_load
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.all_loads
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.log_sum
#print axioms MigrationGeometry.Carrier.CorrectionEstimates.ProfileBounds.bounded
