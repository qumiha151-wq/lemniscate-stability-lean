import Migration.Carrier.MaterialPhase.InverseAngles

/-! # The shrinking spatial scale and invertible physical clock on the open past -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MaterialPhase

section
open Correction SlowHeat
variable {X : Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open Chart Modulation
variable {U V : ℝ → ℝ → ℝ}
variable {τ : ℝ}

def size (X : Fields) (τ t : ℝ) := exp (prim τ (dilation X) t)
def tick (X : Fields) (τ t : ℝ) := size X τ t ^ 4 / densityFactor X ^ 2
def clock (X : Fields) (τ : ℝ) := prim τ (tick X τ)
def back (X : Fields) (τ : ℝ) := Function.invFunOn (clock X τ) (Iio 0)
def times (X : Fields) (τ : ℝ) := clock X τ '' (Iio 0)

theorem size_pos (X : Fields) (τ t : ℝ) : 0<size X τ t := exp_pos _

@[simp] theorem size_anchor (X : Fields) (τ : ℝ) : size X τ τ=1 := by simp [size,prim]
@[simp] theorem clock_anchor (X : Fields) (τ : ℝ) : clock X τ τ=0 := by simp [clock,prim]

namespace Interior
variable (h : Interior X)
include h

theorem size_smooth (r : τ<0) : SmoothTime (size X τ) :=
  fun _ b => (SmoothTime.prim (f:=dilation X) (fun _ u => h.α_smooth u) r _ b).exp

theorem size_t (r : τ<0) (b : t<0) :
    HasDerivAt (size X τ) (size X τ t*dilation X t) t :=
  (SmoothTime.ftc (f:=dilation X) (fun _ u => h.α_smooth u) r b).exp

theorem shrink (r : τ<0) (a : t≤τ) : size X τ t ≤ exp ((t-τ)/2) := by
  have d := intervalIntegral.integral_mono_on (f:=fun _ => (1/2:ℝ)) (g:=dilation X)
    a intervalIntegrable_const (SmoothTime.int (fun _ u => h.α_smooth u) (a.trans_lt r) r)
      (fun x z => ((h.valid.2 x (z.2.trans r.le)).1).le)
  rw [intervalIntegral.integral_const,smul_eq_mul] at d
  apply exp_le_exp.mpr
  rw [prim,intervalIntegral.integral_symm]
  linarith

theorem vanish (r : τ<0) : Tendsto (size X τ) atBot (𝓝 0) := by
  have e : Tendsto (fun t : ℝ => (t-τ)/2) atBot atBot :=
    (tendsto_atBot_add_const_right _ (-τ) tendsto_id).atBot_div_const (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_atBot.comp e) (Eventually.of_forall fun _ => (size_pos _ _ _).le)
    ((eventually_le_atBot τ).mono fun _ b => h.shrink r b)

theorem tick_pos (τ t : ℝ) : 0 < tick X τ t :=
  div_pos (pow_pos (size_pos _ _ _) _) (pow_pos h.factor_pos _)

theorem tick_smooth (r : τ<0) : SmoothTime (tick X τ) :=
  fun _ b => ((h.size_smooth r _ b).pow 4).div_const _

theorem clock_smooth (r : τ<0) : SmoothTime (clock X τ) := (h.tick_smooth r).prim r

theorem clock_t (r : τ<0) (b : t<0) :
    HasDerivAt (clock X τ) (tick X τ t) t := (h.tick_smooth r).ftc r b

theorem clock_mono (r : τ<0) : StrictMonoOn (clock X τ) (Iio 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Iio _)
    (fun _ b => (h.clock_t r b).continuousAt.continuousWithinAt)
  intro x hx
  rw [(h.clock_t r (show x ∈ Iio (0:ℝ) from interior_subset hx)).deriv]
  exact h.tick_pos _ _

end Interior

end

/-! ## The clock image is an open interval with a smooth inverse -/

section
open Correction SlowHeat
variable {X : Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open Chart Modulation
variable {U V : ℝ → ℝ → ℝ}
variable {τ : ℝ}

def stretch (d : ℝ) (p : d≠0) : ℝ ≃L[ℝ] ℝ where
  toFun v := v*d
  invFun v := v/d
  map_add' v w := add_mul _ _ _
  map_smul' a v := mul_assoc _ _ _
  left_inv v := mul_div_cancel_right₀ v p
  right_inv v := div_mul_cancel₀ v p
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

namespace Interior
variable (h : Interior X)
include h

theorem back_clock (r : τ<0) (b : t<0) : back X τ (clock X τ t) = t :=
  (h.clock_mono r).injOn.leftInvOn_invFunOn b

theorem clock_inverse (r : τ<0) (b : t<0) :
    times X τ ∈ 𝓝 (clock X τ t) ∧ ContDiffAt ℝ ∞ (back X τ) (clock X τ t) ∧
      HasDerivAt (back X τ) (tick X τ t)⁻¹ (clock X τ t) := by
  let D := stretch (tick X τ t) (h.tick_pos τ t).ne'
  have d : HasFDerivAt (clock X τ) (D : ℝ →L[ℝ] ℝ) t :=
    (h.clock_t r b).hasFDerivAt
  obtain ⟨i,j,k⟩ := inverse (g:=back X τ) (h.clock_smooth r _ b) d (gt_mem_nhds b)
    (h.clock_mono r).injOn.leftInvOn_invFunOn
  refine ⟨i,j,k.hasDerivAt.congr_deriv ?_⟩
  exact one_div _

theorem times_open (r : τ<0) : IsOpen (times X τ) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨t,b,rfl⟩
  exact (h.clock_inverse r b).1

theorem times_connected (r : τ<0) : OrdConnected (times X τ) :=
  (isPreconnected_Iio.image (clock X τ)
    (fun _ b => (h.clock_t r b).continuousAt.continuousWithinAt)).ordConnected

omit h in
theorem zero_mem (r : τ<0) : 0 ∈ times X τ := ⟨τ,r,clock_anchor X τ⟩

end Interior

end

end MaterialPhase

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.vanish
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.clock_mono
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.clock_inverse
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.times_connected
