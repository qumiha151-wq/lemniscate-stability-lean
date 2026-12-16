import PenalizedMigration.ChargeFamily
import Migration.VariationPosition

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngularReality AngleRecovery
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Parametric GeometricRate

variable {h : ℝ} {n : ℕ} {θ : ℝ → ℝ → ℝ}
  {A : ℝ → ℝ → ℝ → ℝ} {M : ℝ → ℝ → ℝ}

def coeffMean (A : ℝ → ℝ → ℝ → ℝ) (M : ℝ → ℝ → ℝ) : Family :=
  fun z t => drift (A z.1 t) (M z.1 t)

def shiftRate (A : ℝ → ℝ → ℝ → ℝ) : Family :=
  fun z t => slide (A z.1 t) z.2

theorem mean_jets (p : Jets h n (orbit A)) (q : Jets h n (scalarPath M)) :
    Jets h n (coeffMean A M) :=
  p.stress.meanXParam.add (q.mul ((p.jetX 1).pow 2).meanXParam)

theorem shift_jets (p : Jets h n (orbit A)) : Jets h n (shiftRate A) := by
  have v := (p.jetX 1).pow 2
  have w := (v.sub v.meanXParam).primitiveX
  exact w.sub w.meanXParam

theorem phase_jets (p : Jets h n (orbit A)) (q : Jets h n (scalarPath M)) :
    Jets h n (fun z t => rate (A z.1 t) (M z.1 t) z.2) :=
  p.phase_rate.add (q.mul ((p.jetX 2).add ((p.jetX 1).mul (shift_jets p))))

/-- Smoothness in label and parameter up to the two endpoints bootstraps
to every time order by the two evolution equations. -/
theorem Deformation.jets (p : Deformation h θ A M) (j : ℕ) :
    Jets h j (orbit A) ∧ Jets h j (scalarPath M) := by
  induction j with
  | zero => exact ⟨p.phase,p.coeff⟩
  | succ j ih =>
    refine ⟨⟨p.phase,_,fun z t ht => (p.flow z.1 t ht).1 z.2,phase_jets ih.1 ih.2⟩,
      ⟨p.coeff,_,fun z t ht => (p.flow z.1 t ht).2,?_⟩⟩
    exact ((Jets.const h j (-2)).mul ih.2).mul (mean_jets ih.1 ih.2)

def scaleR (r : ℝ) (f : ℝ → ℝ → ℝ) (m : ℝ → ℝ) (t : ℝ) :=
  r*Real.exp (-(∫ u in (0:ℝ)..t, drift (f u) (m u)))

def tangential (f : ℝ → ℝ) (m x : ℝ) := tangentRate f x + m*slide f x
def perpendicular (f : ℝ → ℝ) (m x : ℝ) := normalRate f x + m*iteratedDeriv 1 f x
def motion (f : ℝ → ℝ) (m x : ℝ) : ℂ :=
  tangential f m x • direction (f x) +
  perpendicular f m x • (Complex.I*direction (f x))

def track (b : ℂ) (r : ℝ) (f : ℝ → ℝ → ℝ) (m : ℝ → ℝ) (t : ℝ) :=
  b + ∫ u in (0:ℝ)..t, (scaleR r f m u : ℂ)*motion (f u) (m u) 0

def plane (b : ℂ) (r : ℝ) (f : ℝ → ℝ → ℝ) (m : ℝ → ℝ) :=
  positionFromPhase (track b r f m) (scaleR r f m) f

theorem motion_jets (p : Jets h n (orbit A)) (q : Jets h n (scalarPath M)) :
    PlaneJets h n (fun z t => motion (A z.1 t) (M z.1 t) z.2) :=
  (p.frame.smul (((p.primitive_stress.sub p.primitive_stress.meanXParam).sub
    ((p.jetX 1).mul (p.jetX 2))).add (q.mul (shift_jets p)))).add
      (p.frame.turn.smul (((p.jetX 3).add (((p.jetX 1).pow 3).div_const 2)).neg.add
        (q.mul (p.jetX 1))))

theorem Deformation.radius (p : Deformation h θ A M) (j : ℕ) (r : ℝ) :
    Jets h j (fun z t => scaleR r (A z.1) (M z.1) t) :=
  (Jets.const h j r).mul (mean_jets (p.jets j).1 (p.jets j).2).primitiveT.neg.exp

theorem Deformation.plane (p : Deformation h θ A M) (j : ℕ) (b : ℂ) (r : ℝ) :
    PlaneJets h j (fun z t => Charge.plane b r (A z.1) (M z.1) t z.2) := by
  have q := p.radius j r
  have a := (p.jets j).1
  have v := (motion_jets a (p.jets j).2).relabel (g := fun z : Plane => (z.1,0))
    (contDiff_fst.prodMk contDiff_const)
  exact ((PlaneJets.frozen (contDiff_const (c:=b)) j).add (v.scale q).time).add
    (a.frame.scale q).space

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.Deformation.jets
#print axioms MigrationGeometry.RestartDuhamel.Charge.Deformation.radius
#print axioms MigrationGeometry.RestartDuhamel.Charge.Deformation.plane
