import Migration.LabelSpeed
import Migration.LabelDefect
import Migration.LabelInverse

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


def liftedPhase (g : ℝ → ℂ) (f L : ℝ → ℝ → ℝ) (s : ℝ) : ℝ → ℝ :=
  (corrected (g s) ∘ f s) ∘ L s

/-- A normalised family with arclength origin fixed at zero. -/
structure Frame (Y : ℝ → ℝ → ℂ) (ρ : ℝ → ℝ) (g : ℝ → ℂ)
    (f : ℝ → ℝ → ℝ) (r : ℝ → ℝ) (L : ℝ → ℝ → ℝ) : Prop
    extends ProjectedFamily Y ρ g f where
  scale : ContDiff ℝ ∞ r
  smooth : ContDiff ℝ ∞ (Function.uncurry L)
  pos : ∀ s, 0 < r s
  zero : ∀ s, L s 0 = 0
  shift : ∀ s x, L s (x+period) = L s x + period
  slope : ∀ s x, HasDerivAt (L s) (r s / projectedSpeed ρ g f s (L s x)) x
  length : ∀ s, r s * period = ∫ x in (0:ℝ)..period, projectedSpeed ρ g f s x

variable {Y : ℝ → ℝ → ℂ} {ρ : ℝ → ℝ} {g : ℝ → ℂ} {f : ℝ → ℝ → ℝ}
  {r : ℝ → ℝ} {L : ℝ → ℝ → ℝ}

theorem ProjectedFamily.frame (p : ProjectedFamily Y ρ g f) : ∃ r L, Frame Y ρ g f r L := by
  obtain ⟨r,L,sr,sl,pr,zero,shift,dl,len⟩ := labels p.speed_smooth p.speed_pos p.speed_per
  exact ⟨r,L,p,sr,sl,pr,zero,shift,dl,len⟩

namespace Frame
variable (p : Frame Y ρ g f r L)
include p

theorem origin : ContDiff ℝ ∞ (fun s => (Y s ∘ L s) 0) := by
  simp only [Function.comp_apply,p.zero]
  exact p.sy.comp (contDiff_id.prodMk contDiff_const)

theorem phase : ContDiff ℝ ∞ (Function.uncurry (liftedPhase g f L)) :=
  (corrected_joint p.sf p.sg p.small).comp (contDiff_fst.prodMk p.smooth)

theorem periodic_phase (s : ℝ) : Function.Periodic (liftedPhase g f L s) period := by
  intro x
  simp only [liftedPhase,Function.comp_apply,p.shift,p.pf s (L s x)]

theorem periodic_curve (s : ℝ) : Function.Periodic (Y s ∘ L s) period := by
  intro x
  simp only [Function.comp_apply,p.shift,p.py s (L s x)]

theorem orientation (s x : ℝ) : 0 < deriv (L s) x := by
  rw [(p.slope s x).deriv]
  exact div_pos (p.pos s) (p.speed_pos s _)

theorem velocity (s x : ℝ) :
    HasDerivAt (Y s ∘ L s) ((r s:ℂ)*direction (liftedPhase g f L s x)) x := by
  have d := (p.vel s (L s x)).scomp x (p.slope s x)
  have nz : (projectedSpeed ρ g f s (L s x):ℂ) ≠ 0 := by
    exact_mod_cast (p.speed_pos s (L s x)).ne'
  change HasDerivAt (Y s ∘ L s) (_ • _) x at d
  rw [Complex.real_smul,Complex.ofReal_div,
    ← normalized_direction (g s) (f s (L s x)),← mul_assoc (ρ s:ℂ),← Complex.ofReal_mul] at d
  unfold projectedSpeed at nz d
  rw [← mul_assoc,div_mul_cancel₀ _ nz] at d
  exact d

theorem equal_speed (s x : ℝ) : speed (Y s ∘ L s) x = r s := by
  rw [speed,(p.velocity s x).deriv,norm_mul,unit_direction,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (p.pos s)]

theorem mass_eq (s c : ℝ) :
    Evolution.defectMass (fun a => Y a ∘ L a) c s = Evolution.defectMass Y c s :=
  defect_relabel p.sy p.regular p.smooth p.orientation p.zero p.shift s c

theorem launch : ∃ B A, FromLaunch (fun s => Y s ∘ L s) r (liftedPhase g f L) B A :=
  from_launch p.phase p.scale p.origin p.pos p.periodic_phase p.periodic_curve p.velocity

end Frame

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.ProjectedFamily.frame
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Frame.origin
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Frame.phase
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Frame.periodic_phase
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Frame.periodic_curve
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Frame.orientation
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Frame.velocity
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Frame.equal_speed
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Frame.mass_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Frame.launch
