import PenalizedMigration.Carrier.WindingVelocity

/-! # Closed smooth normalized immersions up to both endpoints -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngularReality AngleRecovery Charge
namespace Winding
set_option maxHeartbeats 425000
variable {h : ℝ} {hh : 0 < h}
open Parametric GeometricRate
variable {m : ℝ} {θ : ℝ → ℝ → ℝ} {A : ℝ → ℝ → ℝ → ℝ} {M : ℝ → ℝ → ℝ}

namespace Family

open Flow

private theorem pick_radius (R : ℝ → ℝ → ℝ)
    (q : ∀ j, Jets h j (fun z t => R z.1 t)) (a : ℝ) :
    ContDiffOn ℝ ∞ (R a) (Ioo 0 h) := by
  have s := joint_smooth (F:=fun z t => R z.1 t) q
  have u : ContDiff ℝ ∞ (fun t : ℝ => (((a,0):Plane),t)) :=
    contDiff_const.prodMk contDiff_id
  exact s.comp u.contDiffOn (fun _ ht => ⟨mem_univ _,ht⟩)

private theorem pick_closed (hh : 0<h) (Y : ℝ → ℝ → ℝ → ℂ)
    (q : ∀ j, PlaneJets h j (fun z t => Y z.1 t z.2)) (a : ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (Y a)) (Icc 0 h ×ˢ (univ : Set ℝ)) := by
  have s := plane_closed (X:=fun z t => Y z.1 t z.2) hh q
  have r : ContDiff ℝ ∞ (fun z : ℝ × ℝ => ((a,z.2),z.1)) :=
    (contDiff_const.prodMk contDiff_snd).prodMk contDiff_fst
  exact s.comp r.contDiffOn (fun _ hz => ⟨mem_univ _,hz.1⟩)

private theorem pick_scale_closed (hh : 0<h) (R : ℝ → ℝ → ℝ)
    (q : ∀ j, Jets h j (fun z t => R z.1 t)) (a : ℝ) :
    ContDiffOn ℝ ∞ (R a) (Icc 0 h) := by
  have s := joint_closed (F:=fun z t => R z.1 t) hh q
  have u : ContDiff ℝ ∞ (fun t : ℝ => (((a,0):Plane),t)) :=
    contDiff_const.prodMk contDiff_id
  exact s.comp u.contDiffOn (fun _ ht => ⟨mem_univ _,ht⟩)

variable (p : Family h m θ A M)
include p

theorem radius_open (r a : ℝ) : ContDiffOn ℝ ∞ (scaleR r (A a) (M a)) (Ioo 0 h) :=
  pick_radius (fun x => scaleR r (A x) (M x)) (fun j => p.radius j r) a

theorem plane_up_to_boundary (hh : 0<h) (b : ℂ) (r a : ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (Charge.plane b r (A a) (M a)))
      (Icc 0 h ×ˢ (univ : Set ℝ)) :=
  pick_closed hh (fun u => Charge.plane b r (A u) (M u)) (fun j => p.plane j b r) a

theorem radius_up_to_boundary (hh : 0<h) (r a : ℝ) :
    ContDiffOn ℝ ∞ (scaleR r (A a) (M a)) (Icc 0 h) :=
  pick_scale_closed hh (fun u => scaleR r (A u) (M u)) (fun j => p.radius j r) a

theorem normalized_plane (i : ∃ n : ℤ, m = (n:ℝ)) (b : ℂ) {r : ℝ} (hr : 0<r) (a : ℝ)
    (closed : Function.Periodic (Charge.plane b r (A a) (M a) 0) period) :
    Normalized h (M a 0/r^2) (scaleR r (A a) (M a)) (fun t => tangential (A a t) (M a t))
      (Charge.plane b r (A a) (M a)) := by
  refine ⟨scale_pos hr _ _,position_cont p b r a,position_open p b r a,
    fun t ht => ⟨plane_periodic p i b r a closed ht,native_regular p b hr a t⟩,
    ?_,fun _ ht x => native_law p b hr a ht x⟩
  intro t _ x
  have e := (geometric_frame (γ:=Charge.plane b r (A a) (M a) t)
    (p.smooth a t) (scale_pos hr (A a) (M a) t)
    (fun y => (slice_derivative p b r a t y).deriv) x 0).1
  rw [e,Complex.real_smul]
  exact (slice_derivative p b r a t x).deriv

end Family

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Family.normalized_plane
#print axioms MigrationGeometry.Carrier.Winding.Family.plane_up_to_boundary
