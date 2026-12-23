import Migration.Carrier.Ordinary.TurningReconstruction
import Migration.ContinuationCanonical
import Migration.Carrier.AffineCell.PhysicalAngle

/-! # Finite arclength evolution with inverse clock and prescribed initial trace -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Ordinary

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}

open Flow RestartDuhamel.MaterialGauge
variable {γ : ℝ → ℂ} {n : ℤ} {u v a b : ℝ → ℝ} {P : ℝ} {Z : ℝ → ℝ → ℂ} {z₀ : ℂ}

/-- A finite physical interval with a genuine inverse clock and fixed
arclength labels at launch. -/
structure Journey (γ : ℝ → ℂ) where
  n : ℤ
  r : ℝ
  h : ℝ
  θ : ℝ → ℝ → ℝ
  time : ℝ → ℝ
  data : Prepared γ n r (θ 0)
  path : Pathway h n θ
  clock : NativeClock r h (raised n θ) time

namespace Journey
variable (A : Journey γ)

def φ := raised A.n A.θ
def H := runTime A.r A.φ A.h
def speed (t : ℝ) := radiusFromPhase A.r A.φ (A.time t)
def angle (t : ℝ) := A.φ (A.time t)

theorem frame : LiftLaw A.h (radiusFromPhase A.r A.φ) A.φ := A.path.frame A.r

theorem time_zero : A.time 0 = 0 := A.clock.start

theorem inside (i : t ∈ Icc 0 A.H) : A.time t ∈ Icc 0 A.h := (A.clock.read t i).1

theorem interior (i : t ∈ Ioo 0 A.H) : A.time t ∈ Ioo 0 A.h := by
  obtain ⟨inc,val⟩ := A.clock.read _ (Ioo_subset_Icc_self i)
  refine ⟨lt_of_le_of_ne inc.1 ?_,lt_of_le_of_ne inc.2 ?_⟩
  · intro e
    rw [←e,runTime_zero] at val
    exact i.1.ne val
  · intro e
    rw [e] at val
    exact i.2.ne val.symm

theorem time_rate (i : t ∈ Ioo 0 A.H) : HasDerivAt A.time (A.speed t ^ 4)⁻¹ t := by
  have d := A.clock.rate _ i
  rw [inv_pow] at d
  exact d

theorem pos (t : ℝ) : 0 < A.speed t := metric_positive A.data.pos A.φ _

theorem speed_zero : A.speed 0 = A.r := by rw [speed,time_zero,metric_launch]

theorem angle_zero : A.angle 0 = A.φ 0 := by rw [angle,time_zero]

theorem regular (t : ℝ) : ContDiff ℝ ∞ (A.angle t) := A.path.angular _

theorem speed_cont : Continuous A.speed := (A.path.r_cont A.r).comp A.clock.cont

theorem angle_rate (i : t ∈ Ioo 0 A.H) (x : ℝ) :
    HasDerivAt (fun s => A.angle s x)
      ((A.speed t ^ 4)⁻¹ * AngleRecovery.phaseRate (A.angle t) x) t :=
  (A.path.lift_rate (A.interior i) x).scomp t (A.time_rate i)

theorem speed_rate (i : t ∈ Ioo 0 A.H) :
    HasDerivAt A.speed ((A.speed t ^ 4)⁻¹ *
      (-A.speed t * AngleRecovery.average (AngleRecovery.stress (A.angle t)))) t :=
  (A.path.r_rate A.r _).scomp t (A.time_rate i)

end Journey

theorem Pathway.inverse (p : Pathway h m θ) (hr : 0 < r) (hh : 0 < h) :
    ∃ w, NativeClock r h (raised m θ) w := by
  let R := radiusFromPhase r (raised m θ)
  have c : Continuous (fun s => (R s)⁻¹) :=
    (p.r_cont r).inv₀ (fun s => (metric_positive hr _ s).ne')
  obtain ⟨_,w,b,d,e,i,g⟩ := OneSided.Clock.exists_inverse _ c
    (fun s => inv_pos.mpr (metric_positive hr _ s)) hh
  simp only [OneSided.Clock.elapsed,inv_pow,inv_inv,R] at e i g
  exact ⟨w,b,d,e,i,fun t it => by simpa only [inv_pow] using g t it⟩

theorem Prepared.travel (p : Prepared γ n r f) (ht : 0 < T) :
    ∃ A : Journey γ, T < A.H := by
  obtain ⟨h,θ,hh,q,start,finish⟩ := reach n p.cycle p.smooth p.pos p.closed ht
  obtain ⟨w,clock⟩ := q.inverse p.pos hh
  exact ⟨⟨n,r,h,θ,w,by rw [start]; exact p,q,clock⟩,finish⟩

end

/-! ## Constant-speed immersion and all spatial jets up to time zero -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}

open Smoothing AffineCell
variable {a b : ℝ} {γ : ℝ → ℂ}
namespace Journey
variable (A : Journey γ)

theorem angle_slab (a b : ℝ) (j : ℕ) : ArcGauge.Slab a b j A.angle := by
  refine ⟨fun t _ => (A.regular t).of_le (WithTop.coe_le_coe.mpr le_top),fun i _ => ?_⟩
  exact (A.path.jets i).comp
    ((A.clock.cont.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)

def base := movingBase (γ 0) 0 (radiusFromPhase A.r A.φ) A.φ

def curve (t : ℝ) :=
  positionFromPhase (A.base) (radiusFromPhase A.r A.φ) A.φ (A.time t)

def field (t x : ℝ) := A.speed t • direction (A.angle t x)

theorem field_cont : Continuous (Function.uncurry A.field) := by
  have c := A.path.lift_cont.comp
    ((A.clock.cont.comp continuous_fst).prodMk continuous_snd)
  exact (A.speed_cont.comp continuous_fst).smul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp c).mul continuous_const))

theorem vector_cont (t : ℝ) : Continuous (A.field t) :=
  A.field_cont.comp (f:=fun x => (t,x)) (continuous_const.prodMk continuous_id)

theorem field_slab (a b : ℝ) (j : ℕ) : ArcGauge.Slab a b j A.field := by
  have u : ArcGauge.Slab a b j (fun t _ => A.speed t) :=
    ArcGauge.slab_fixed (A.speed_cont.comp continuous_subtype_val)
  exact u.smul ((A.angle_slab a b j).map (H:=direction) fun _ _ _ =>
    (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const).cexp)

theorem base_d  (s : ℝ) : HasDerivAt (A.base)
    ((radiusFromPhase A.r A.φ s : ℂ) * AngleRecovery.velocity (A.φ s) 0) s := by
  have p := A.path
  have c := (radial_quantities A.φ A.r p.lift_cont (p.jets 1) (p.jets 2) (p.jets 3)).2.2
  exact (c.integral_hasStrictDerivAt (a:=0) (b:=s)).hasDerivAt.const_add _

theorem formula (t x : ℝ) :
    A.curve t x = A.base (A.time t) + ∫ y in (0:ℝ)..x, A.field t y := by
  simp only [curve,positionFromPhase,density,field,Complex.real_smul,speed,angle]

theorem curve_cont  : Continuous (Function.uncurry (A.curve)) := by
  have v : Continuous (A.base) :=
    continuous_iff_continuousAt.mpr fun _ => (A.base_d _).continuousAt
  change Continuous (fun q : ℝ × ℝ => A.curve q.1 q.2)
  simp only [formula]
  exact ((v.comp A.clock.cont).comp continuous_fst).add
    (intervalIntegral.continuous_parametric_primitive_of_continuous (μ:=volume) (a₀:=0)
      (f:=A.field) A.field_cont)

theorem curve_d (t x : ℝ) : HasDerivAt (A.curve t) (A.field t x) x := by
  rw [show A.curve t = _ from funext (A.formula t)]
  exact (intervalIntegral.integral_hasDerivAt_right ((A.vector_cont t).intervalIntegrable _ _)
    (A.vector_cont t).stronglyMeasurable.stronglyMeasurableAtFilter
    (A.vector_cont t).continuousAt).const_add _

theorem slab (a b : ℝ) (j : ℕ) : ArcGauge.Slab a b j (A.curve) :=
  (ArcGauge.slab_succ ((A.curve_cont).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (fun t _ => A.curve_d t) (A.field_slab a b j)).lower (Nat.le_succ _)

theorem field_norm (t x : ℝ) : ‖A.field t x‖ = A.speed t := by
  simp [field,direction,Complex.norm_exp,abs_of_pos (A.pos t)]

theorem nonzero (t x : ℝ) : deriv (A.curve t) x ≠ 0 := by
  rw [(A.curve_d t x).deriv,← norm_ne_zero_iff,A.field_norm]
  exact (A.pos t).ne'

theorem cycle (i : t ∈ Icc 0 A.H) : Function.Periodic (A.curve t) period :=
  A.path.closed_curve A.r A.base A.data.closed (A.inside i)

theorem start : A.curve 0 = γ := by
  have y : A.curve 0 0 = γ 0 := by simp [formula,base,movingBase,time_zero]
  have l (x : ℝ) : HasDerivAt (A.curve 0 - γ) 0 x := by
    have v := A.curve_d 0 x
    rw [field,speed_zero,angle_zero,Complex.real_smul] at v
    simpa only [φ,raised,sub_self] using v.sub (A.data.tangent x)
  funext x
  have m := is_const_of_deriv_eq_zero (fun s => (l s).differentiableAt) (fun s => (l s).deriv) x 0
  simpa only [Pi.sub_apply,y,sub_self,sub_eq_zero] using m

end Journey

end

end Ordinary

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Ordinary.Prepared.travel
#print axioms MigrationGeometry.Carrier.Ordinary.Journey.angle_rate
#print axioms MigrationGeometry.Carrier.Ordinary.Journey.start
#print axioms MigrationGeometry.Carrier.Ordinary.Journey.slab
#print axioms MigrationGeometry.Carrier.Ordinary.Journey.cycle
