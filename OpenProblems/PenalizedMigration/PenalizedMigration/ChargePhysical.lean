import PenalizedMigration.ChargeMotion
import PenalizedMigration.ChargeClosed
import PenalizedMigration.ChargeFrame

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngularReality AngleRecovery
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

open Parametric GeometricRate

variable {h : ℝ} {n : ℕ} {θ : ℝ → ℝ → ℝ}
  {A : ℝ → ℝ → ℝ → ℝ} {M : ℝ → ℝ → ℝ}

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

variable (p : Deformation h θ A M)
include p

theorem radius_open (r a : ℝ) : ContDiffOn ℝ ∞ (scaleR r (A a) (M a)) (Ioo 0 h) :=
  pick_radius (fun x => scaleR r (A x) (M x)) (fun j => p.radius j r) a

theorem plane_up_to_boundary (hh : 0<h) (b : ℂ) (r a : ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (plane b r (A a) (M a)))
      (Icc 0 h ×ˢ (univ : Set ℝ)) :=
  pick_closed hh (fun u => plane b r (A u) (M u)) (fun j => p.plane j b r) a

theorem radius_up_to_boundary (hh : 0<h) (r a : ℝ) :
    ContDiffOn ℝ ∞ (scaleR r (A a) (M a)) (Icc 0 h) :=
  pick_scale_closed hh (fun u => scaleR r (A u) (M u)) (fun j => p.radius j r) a

theorem normalized_plane (b : ℂ) {r : ℝ} (hr : 0<r) (a : ℝ)
    (closed : Function.Periodic (plane b r (A a) (M a) 0) period) :
    Normalized h (M a 0/r^2) (scaleR r (A a) (M a)) (fun t => tangential (A a t) (M a t))
      (plane b r (A a) (M a)) := by
  refine ⟨scale_pos hr _ _,position_cont p b r a,position_open p b r a,
    fun t ht => ⟨plane_periodic p b r a closed ht,native_regular p b hr a t⟩,
    ?_,fun _ ht x => native_law p b hr a ht x⟩
  intro t _ x
  have e := (geometric_frame (γ:=plane b r (A a) (M a) t)
    (p.smooth a t) (scale_pos hr (A a) (M a) t)
    (fun y => (slice_derivative p b r a t y).deriv) x 0).1
  rw [e,Complex.real_smul]
  exact (slice_derivative p b r a t x).deriv

/-- Solve the label equation, then undo the angular clock. -/
theorem physical_lift (hh : 0<h) (b : ℂ) {r : ℝ} (hr : 0<r) (a : ℝ)
    (closed : Function.Periodic (plane b r (A a) (M a) 0) period) :
    ∃ T X l, Physical T (M a 0 / r^2) X ∧ X 0 = plane b r (A a) (M a) 0 ∧
      X T = plane b r (A a) (M a) h ∘ l ∧ Function.Surjective l := by
  let Y := plane b r (A a) (M a)
  obtain ⟨T,c,q⟩ := clock_path hh (p.scale_cont r a) (scale_pos hr _ _) (radius_open p r a)
  obtain ⟨Z,z⟩ := coordinates p hh a
  refine ⟨T,fun t => riding Y Z (c t),Z h,(normalized_plane p b hr a closed).physical z q
    (radius_up_to_boundary p hh r a) (plane_up_to_boundary p hh b r a),
    ?_,congrArg (riding Y Z) q.finish,z.onto _⟩
  funext x
  simp only [q.start,riding,Function.comp_apply,z.start,Y]

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.radius_open
#print axioms MigrationGeometry.RestartDuhamel.Charge.normalized_plane
#print axioms MigrationGeometry.RestartDuhamel.Charge.physical_lift
