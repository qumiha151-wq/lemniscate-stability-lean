import PenalizedMigration.Carrier.ReferenceModes

/-! # A closed-slab variation-of-constants identity for arbitrary spectral forcing -/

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

theorem mode_to_mild (hh : 0<h) (d : Data) (x y : Spectrum h)
    (initial : ∀n, x n ⟨0,⟨le_rfl,hh.le⟩⟩=d n)
    (strong : ∀(n:ℤ) (s:ℝ), s∈Ioo 0 h →
      HasDerivAt (IccExtend hh.le (x n))
        ((1+(n:ℝ)^2:ℝ) • IccExtend hh.le (y n) s -
          ((n:ℝ)^4:ℝ) • IccExtend hh.le (x n) s) s) :
    heat h d + lift hh y = x := by
  apply Subtype.ext;funext n
  apply ContinuousMap.ext;intro t
  let w:=1+(n:ℝ)^2
  let g:=IccExtend hh.le (x n)
  let f:=IccExtend hh.le (y n)
  have cf : Continuous f := continuous_IccExtend_iff.mpr (y n).continuous
  have cg : Continuous g := continuous_IccExtend_iff.mpr (x n).continuous
  have wf : Continuous (fun s:ℝ=>w • f s) := cf.const_smul w
  have e:=mode_of_deriv (n:=(n:ℝ)) t.property.1 cg wf
    (f:=fun s=>w • f s) (fun s hs=>strong n s ⟨hs.1,hs.2.trans_le t.property.2⟩)
  have split : RestartDuhamel.mode n (fun s=>w • f s) t=w • RestartDuhamel.mode n f t := by
    unfold RestartDuhamel.mode
    rw [←intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr;intro s _
    change _*(w • f s)=w • (_*f s)
    simp only [Complex.real_smul];ring
  rw [split] at e
  have g0 : g 0=d n := (IccExtend_of_mem hh.le _ (show 0∈Icc 0 h from ⟨le_rfl,hh.le⟩)).trans (initial n)
  have gt : g (t:ℝ)=x n t := IccExtend_of_mem hh.le _ t.property
  rw [gt,g0] at e
  exact e.symm

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.mode_to_mild
