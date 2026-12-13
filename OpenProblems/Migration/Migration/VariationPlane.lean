import Migration.VariationComplex
import Migration.VariationTimeIntegral
import Migration.VariationFunctions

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

open GeometricRate

variable {H : ℝ} {n : ℕ} {X : ComplexFamily} {F : Family}

theorem PlaneJets.time (p : PlaneJets H n X) :
    PlaneJets H n (fun z t => ∫ u in (0:ℝ)..t, X z u) := by
  have it (z : Plane) (t : ℝ) (ht : t∈Icc 0 H) :
      IntervalIntegrable (X z) volume 0 t := by
    have c : ContinuousOn (X z) (Icc 0 H) :=
      continuousOn_iff_continuous_domRestrict.mpr
        (p.continuous.comp (continuous_const.prodMk continuous_id))
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact c.mono (Icc_subset_Icc_right ht.2)
  exact ⟨p.re.primitiveT.congr (fun z t ht => (Complex.reCLM.intervalIntegral_comp_comm (it z t ht)).symm),
    p.im.primitiveT.congr (fun z t ht => (Complex.imCLM.intervalIntegral_comp_comm (it z t ht)).symm)⟩

theorem PlaneJets.frozen {f : Plane → ℂ} (sm : ContDiff ℝ ∞ f) (n : ℕ) :
    PlaneJets H n (fun z _ => f z) :=
  ⟨Jets.frozen (Complex.reCLM.contDiff.comp sm) n,Jets.frozen (Complex.imCLM.contDiff.comp sm) n⟩

theorem PlaneJets.relabel (p : PlaneJets H n X) {g : Plane → Plane} (sm : ContDiff ℝ ∞ g) :
    PlaneJets H n (fun z t => X (g z) t) :=
  ⟨p.re.relabel sm,p.im.relabel sm⟩

theorem Jets.frame (p : Jets H n F) :
    PlaneJets H n (fun z t => direction (F z t)) := by
  constructor
  · simpa [direction,Complex.exp_re] using p.cos
  · simpa [direction,Complex.exp_im] using p.sin

theorem Jets.native_velocity (p : Jets H n F) :
    PlaneJets H n (fun z t => velocity (angleAt F z t) z.2) :=
  (p.frame.smul ((p.primitive_stress.sub p.primitive_stress.meanXParam).sub
    ((p.jetX 1).mul (p.jetX 2)))).add
      (p.frame.turn.smul ((p.jetX 3).add (((p.jetX 1).pow 3).div_const 2)).neg)

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.PlaneJets.time
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Jets.native_velocity
