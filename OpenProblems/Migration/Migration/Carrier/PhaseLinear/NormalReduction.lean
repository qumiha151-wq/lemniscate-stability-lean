import Migration.Carrier.PhaseLinear.DilationInverse
import Migration.Carrier.PhaseLinear.PhaseInverse
import Migration.Carrier.Center.CenterInverse

/-! # The leading physical variation and its spatial scales -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace PhaseLinear

section

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

variable {A B σ : ℝ}

open Modulation
variable {e τ : ℝ} (W : ℝ → ℝ → ℂ)

def speed (e : ℝ) := clockFactor * e^2

theorem speed_pos (s : e ≠ 0) : 0 < speed e :=
  mul_pos clock_pos (sq_pos_of_ne_zero s)

theorem dilation (h : A ≤ B) (s : e ≠ 0) :
    Dilation A B (A/speed e) (B/speed e) (speed e) :=
  ⟨speed_pos s,div_le_div_of_nonneg_right h (speed_pos s).le,
    mul_div_cancel₀ _ (speed_pos s).ne',mul_div_cancel₀ _ (speed_pos s).ne'⟩

def field (e : ℝ) (τ x : ℝ) := (speed e : ℂ)⁻¹ * W (slowTime e τ) (e*x)

theorem field_t (s : e ≠ 0) (τ x : ℝ) :
    Modulation.dt (field W e) τ x = Modulation.dt W (slowTime e τ) (e*x) := by
  unfold Modulation.dt field
  change deriv (fun u => (speed e:ℂ)⁻¹ * W (speed e * u) (e*x)) τ = _
  rw [deriv_const_mul_field,deriv_comp_mul_left (speed e) (fun u => W u (e*x)),
    Complex.real_smul,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (speed_pos s).ne')]
  rfl

theorem field_x (e τ x : ℝ) :
    da (field W e) τ x = ((speed e:ℂ)⁻¹*e) * da W (slowTime e τ) (e*x) := by
  unfold da field
  rw [deriv_const_mul_field,deriv_comp_mul_left,Complex.real_smul,mul_assoc]

theorem field_xx (s : e ≠ 0) (τ x : ℝ) :
    da (da (field W e)) τ x =
      (clockFactor:ℂ)⁻¹ * da (da W) (slowTime e τ) (e*x) := by
  rw [da,show da (field W e) τ =
      fun y => ((speed e:ℂ)⁻¹ * e) * da W (slowTime e τ) (e*y) from funext (field_x W e τ),
    deriv_const_mul_field,deriv_comp_mul_left,Complex.real_smul]
  have n := Complex.ofReal_ne_zero.mpr s
  rw [speed,Complex.ofReal_mul,Complex.ofReal_pow,mul_inv_rev]
  unfold da
  field_simp

end

/-! ## Exact reduction of the leading normal variation to the macroscopic equation -/

section

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

variable {A B σ : ℝ}

open Modulation
variable {e τ : ℝ} (W : ℝ → ℝ → ℂ)

theorem scaled_x (s : e ≠ 0) (τ x : ℝ) :
    (e:ℂ) * da (field W e) τ x =
      (clockFactor:ℂ)⁻¹ * da W (slowTime e τ) (e*x) := by
  have n := Complex.ofReal_ne_zero.mpr s
  rw [field_x,speed,Complex.ofReal_mul,Complex.ofReal_pow,mul_inv_rev]
  field_simp

theorem differential_scale (z a h j : ℂ) (r : ℝ) :
    rateD z a ((r:ℂ)*h) ((r:ℂ)*j) = (r:ℂ)*rateD z a h j := by
  simp only [rateD,phaseRate,mul_div_assoc,
    map_mul,Complex.conj_ofReal]
  ring

theorem normalized_operator (s : e ≠ 0) (τ x : ℝ) (z a : ℂ) :
    Horizontal.slowOp e z a (da (field W e) τ x) (da (da (field W e)) τ x)
        (Modulation.dt (field W e) τ x) =
      linearPhase z a (da W (slowTime e τ) (e*x))
        (da (da W) (slowTime e τ) (e*x)) (Modulation.dt W (slowTime e τ) (e*x)) := by
  rw [Horizontal.slowOp,field_t W s,field_xx W s,scaled_x W s,← Complex.ofReal_inv,
    differential_scale,Complex.ofReal_inv,mul_inv_cancel_left₀
      (Complex.ofReal_ne_zero.mpr clock_pos.ne')]
  rfl

theorem principal_input (s : e ≠ 0) (τ x : ℝ) :
    Horizontal.principal Y (e,x,slowTime e τ,e*x)
      (da (field W e) τ x) (da (da (field W e)) τ x) (Modulation.dt (field W e) τ x) =
    transverse x (linearized Y W (slowTime e τ) (e*x) / da Y (slowTime e τ) (e*x)) := by
  unfold Horizontal.principal
  rw [normalized_operator W s]
  rfl

end

/-! ## The higher derivative cost is an explicit power of the cell size -/

section

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

variable {A B σ : ℝ}

open Modulation
variable {e τ : ℝ} (W : ℝ → ℝ → ℂ)

theorem all_space (e τ : ℝ) (k : ℕ) :
    iteratedDeriv k (field W e τ) =
      fun x => ((speed e:ℂ)⁻¹*(e:ℂ)^k) * iteratedDeriv k (W (slowTime e τ)) (e*x) := by
  induction k with
  | zero => simp; rfl
  | succ k ih =>
    funext x
    rw [iteratedDeriv_succ,ih,deriv_const_mul_field,deriv_comp_mul_left,
      Complex.real_smul,iteratedDeriv_succ,pow_succ]
    ring

theorem space_excess (s : e ≠ 0) (τ x : ℝ) (k : ℕ) :
    iteratedDeriv (k+2) (field W e τ) x =
      ((clockFactor:ℂ)⁻¹*(e:ℂ)^k) * iteratedDeriv (k+2) (W (slowTime e τ)) (e*x) := by
  have n := Complex.ofReal_ne_zero.mpr s
  rw [all_space,speed,Complex.ofReal_mul,Complex.ofReal_pow,mul_inv_rev,pow_add]
  field_simp

theorem time_excess (s : e ≠ 0) (τ x : ℝ) (k : ℕ) :
    deriv (fun u => iteratedDeriv k (field W e u) x) τ =
      (e:ℂ)^k * deriv (fun u => iteratedDeriv k (W u) (e*x)) (slowTime e τ) := by
  simp only [all_space]
  change deriv (fun u => ((speed e:ℂ)⁻¹*(e:ℂ)^k) *
      iteratedDeriv k (W (speed e * u)) (e*x)) τ = _
  rw [deriv_const_mul_field,
    deriv_comp_mul_left (speed e) (fun u => iteratedDeriv k (W u) (e*x)),Complex.real_smul,
    mul_right_comm _ ((e:ℂ)^k),inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (speed_pos s).ne'),
    mul_comm]
  rfl

end

/-! ## Two-coordinate form of the exact leading normal variation -/

section

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

variable {A B σ : ℝ}

open Modulation
variable {e τ : ℝ} (W : ℝ → ℝ → ℂ)

def normal (x : ℝ) (i : Bool) := if i then Center.normalY x else Center.normalX x

def along (x : ℝ) (v : Vec) := normal x false * v false + normal x true * v true

def residual (P : MovingFrame.System) (t a : ℝ) (w u h j : Vec) :=
  w - P.action t a u h j

def normalSymbol (D : Tangent) (t a x : ℝ) (w u h j : Vec) :=
  along x (act D.divide.mat t a (residual D.system t a w u h j))

theorem along_pair (x : ℝ) (u : ℂ) : along x (pair u) = (transverse x u : ℂ) := by
  simp [along,normal,Center.normalX,Center.normalY,transverse,T,pair]
  ring

theorem Tangent.Fits.symbol {D : Tangent} (g : D.Fits Y A B) (p : t ∈ Icc A B)
    (a x : ℝ) (w u h j : ℂ) :
    normalSymbol D t a x (pair w) (pair u) (pair h) (pair j) =
      (transverse x (linearPhase (da Y t a) (da (da Y) t a) h j w / da Y t a) : ℂ) := by
  rw [normalSymbol,residual,g.linearized p,D.divided,g t p,along_pair]

theorem Tangent.Fits.physical {D : Tangent} (g : D.Fits Y A B)
    (s : e ≠ 0) (r : slowTime e τ ∈ Icc A B) (x : ℝ) :
    normalSymbol D (slowTime e τ) (e*x) x (pair (Modulation.dt W (slowTime e τ) (e*x)))
      (pair (W (slowTime e τ) (e*x))) (pair (da W (slowTime e τ) (e*x)))
      (pair (da (da W) (slowTime e τ) (e*x))) =
    (Horizontal.principal Y (e,x,slowTime e τ,e*x)
      (da (field W e) τ x) (da (da (field W e)) τ x) (Modulation.dt (field W e) τ x) : ℂ) := by
  rw [principal_input W s,g.symbol r]
  rfl

end

end PhaseLinear

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.PhaseLinear.dilation
#print axioms MigrationGeometry.Carrier.PhaseLinear.field_t
#print axioms MigrationGeometry.Carrier.PhaseLinear.field_x
#print axioms MigrationGeometry.Carrier.PhaseLinear.field_xx
#print axioms MigrationGeometry.Carrier.PhaseLinear.scaled_x
#print axioms MigrationGeometry.Carrier.PhaseLinear.differential_scale
#print axioms MigrationGeometry.Carrier.PhaseLinear.normalized_operator
#print axioms MigrationGeometry.Carrier.PhaseLinear.principal_input
#print axioms MigrationGeometry.Carrier.PhaseLinear.space_excess
#print axioms MigrationGeometry.Carrier.PhaseLinear.time_excess
#print axioms MigrationGeometry.Carrier.PhaseLinear.along_pair
#print axioms MigrationGeometry.Carrier.PhaseLinear.Tangent.Fits.symbol
#print axioms MigrationGeometry.Carrier.PhaseLinear.Tangent.Fits.physical
