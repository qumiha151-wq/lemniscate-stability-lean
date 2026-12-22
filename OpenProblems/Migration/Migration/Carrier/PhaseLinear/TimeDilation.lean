import Migration.Carrier.MovingFrame.OrthogonalSystem

/-! # Positive time rescaling, continuous paths and the primitive of an integrable class -/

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

structure Dilation (A B a b σ : ℝ) : Prop where
  pos : 0 < σ
  le : a ≤ b
  left : σ*a = A
  right : σ*b = B

namespace Dilation
variable (g : Dilation A B a b σ)

include g

theorem slow_le : A ≤ B := by
  rw [← g.left,← g.right]
  exact mul_le_mul_of_nonneg_left g.le g.pos.le

theorem clock : Clock A B a b σ := by
  refine ⟨g.le,fun t s => ?_⟩
  rw [← g.left,← g.right]
  exact ⟨mul_le_mul_of_nonneg_left s.1 g.pos.le,mul_le_mul_of_nonneg_left s.2 g.pos.le⟩

theorem inv : Dilation a b A B σ⁻¹ :=
  ⟨inv_pos.mpr g.pos,g.slow_le,by rw [← g.left,inv_mul_cancel_left₀ g.pos.ne'],
    by rw [← g.right,inv_mul_cancel_left₀ g.pos.ne']⟩

def map : C(Icc a b,Icc A B) :=
  ⟨fun t => ⟨σ*t,g.clock.range t t.property⟩,
    (continuous_const.mul continuous_subtype_val).subtype_mk _⟩

theorem map_val (t : Icc a b) : (g.map t : ℝ) = σ*t := rfl

theorem map_left (t : Icc A B) : g.map (g.inv.map t) = t :=
  Subtype.ext (mul_inv_cancel_left₀ g.pos.ne' (t:ℝ))

theorem map_right (t : Icc a b) : g.inv.map (g.map t) = t :=
  Subtype.ext (inv_mul_cancel_left₀ g.pos.ne' (t:ℝ))

end Dilation

end

/-! ## The continuous pullback preserves sup norms and scales interval mass exactly -/

section

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

variable {A B σ : ℝ}

namespace Dilation
variable (g : Dilation A B a b σ)

def path : Paths A B →L[ℂ] Paths a b :=
  ContinuousMap.compCLM ℂ ℂ g.map

theorem path_apply (f : Paths A B) (t : Icc a b) : g.path f t = f (g.map t) := rfl

theorem path_left (f : Paths A B) : g.inv.path (g.path f) = f := by
  ext t
  rw [path_apply,path_apply,map_left]

theorem path_right (f : Paths a b) : g.path (g.inv.path f) = f := by
  ext t
  rw [path_apply,path_apply,map_right]

theorem path_le (f : Paths A B) : ‖g.path f‖ ≤ ‖f‖ :=
  path_bound (norm_nonneg _) fun t => f.norm_coe_le_norm (g.map t)

theorem path_norm (f : Paths A B) : ‖g.path f‖ = ‖f‖ :=
  le_antisymm (g.path_le f) (by simpa only [g.path_left] using g.inv.path_le (g.path f))

theorem path_mass (f : Paths A B) :
    ‖incl a b (g.path f)‖ = σ⁻¹ * ‖incl A B f‖ := by
  have s (t : Icc a b) : g.path f t = liftPath g.slow_le f (σ*t) :=
    (liftPath_eq g.slow_le f (g.map t)).symm
  rw [incl_norm_of_eq g.le (g:=fun t => liftPath g.slow_le f (σ*t)) s,
    incl_norm g.slow_le,timeMass,timeMass]
  rw [intervalIntegral.integral_comp_mul_left (fun t => ‖liftPath g.slow_le f t‖) g.pos.ne',
    g.left,g.right,smul_eq_mul]

end Dilation

end

/-! ## Rescaling the actual time-integral space by density -/

section

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

variable {A B σ : ℝ}

namespace Dilation
variable (g : Dilation A B a b σ)

def mass : Data A B →L[ℂ] Data a b :=
  extendPath ((incl a b).comp g.path).toLinearMap

theorem mass_incl (f : Paths A B) : g.mass (incl A B f) = incl a b (g.path f) :=
  extendPath_eq (T:=((incl a b).comp g.path).toLinearMap) (M:=σ⁻¹)
    (fun y => (g.path_mass y).le) f

theorem mass_left (f : Data A B) : g.inv.mass (g.mass f) = f := by
  refine dense_identity (g.inv.mass.continuous.comp g.mass.continuous)
    continuous_id ?_ f
  intro y
  simp only [Function.comp_apply,id_eq,mass_incl,g.path_left]

theorem mass_right (f : Data a b) : g.mass (g.inv.mass f) = f := by
  refine dense_identity (g.mass.continuous.comp g.inv.mass.continuous)
    continuous_id ?_ f
  intro y
  simp only [Function.comp_apply,id_eq,mass_incl,g.path_right]

theorem mass_norm (f : Data A B) : ‖g.mass f‖ = σ⁻¹ * ‖f‖ := by
  refine dense_identity g.mass.continuous.norm (continuous_const.mul continuous_norm) ?_ f
  intro y
  rw [mass_incl,path_mass]
  rfl

theorem mass_inv_norm (f : Data a b) : ‖g.inv.mass f‖ = σ * ‖f‖ := by
  rw [mass_norm,inv_inv]

end Dilation

end

/-! ## The primitive and the derivative in physical time -/

section

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

variable {A B σ : ℝ}

namespace Dilation
variable (g : Dilation A B a b σ)

theorem cumulative_path (t : Icc a b) (f : Paths A B) :
    cumulative t (incl a b (g.path f)) =
      (σ:ℂ)⁻¹ * cumulative (g.map t) (incl A B f) := by
  have e (u : Icc a b) : g.path f u = liftPath g.slow_le f (σ*u) :=
    (liftPath_eq g.slow_le f (g.map u)).symm
  rw [cumulative_incl (g:=fun s => liftPath g.slow_le f (σ*s)) e t,
    cumulative_incl (g:=liftPath g.slow_le f) (fun u => (liftPath_eq g.slow_le f u).symm),
    intervalIntegral.integral_comp_mul_left (liftPath g.slow_le f) g.pos.ne',
    g.left,g.map_val,Complex.real_smul,Complex.ofReal_inv]

theorem cumulative_mass (t : Icc a b) (f : Data A B) :
    cumulative t (g.mass f) = (σ:ℂ)⁻¹ * cumulative (g.map t) f := by
  refine dense_identity ((cumulative t).continuous.comp g.mass.continuous)
    (continuous_const.mul (cumulative (g.map t)).continuous) ?_ f
  intro y
  simp only [Function.comp_apply,Pi.mul_apply,g.mass_incl,g.cumulative_path]

theorem motion {y : Paths A B} {f : Data A B} (h : Evolves y f) :
    Evolves ((σ:ℂ)⁻¹ • g.path y) (g.mass f) := by
  intro t s
  rw [ContinuousMap.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,smul_eq_mul,
    path_apply,path_apply,← mul_sub,h,g.cumulative_mass,g.cumulative_mass,mul_sub]

end Dilation

end

end PhaseLinear

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.clock
#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.inv
#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.map_left
#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.map_right
#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.path_left
#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.path_right
#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.path_norm
#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.path_mass
#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.mass_incl
#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.mass_norm
#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.mass_right
#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.cumulative_mass
#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.motion
