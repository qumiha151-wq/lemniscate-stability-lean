import Migration.MaterialAngleLift
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Convex

noncomputable section
open Set MeasureTheory Filter
namespace MigrationGeometry.RestartDuhamel.ProjectedAngle

/-- The mean of a continuous unit tangent field whose derivative at the
start of a period is nonzero lies strictly inside the unit disk. -/
theorem norm_mean_lt_one {P:ℝ} (hp:0<P) {T:ℝ→ℂ} (cont:Continuous T)
    (unit:∀x,‖T x‖=1) {v:ℂ} (d:HasDerivAt T v 0) (nz:v≠0) :
    ‖P⁻¹ • (∫s in 0..P,T s)‖<1 := by
  let K:=Icc (0:ℝ) P
  have le:∀ᵐ s ∂volume.restrict K,‖T s‖≤1:=Eventually.of_forall (fun s=>(unit s).le)
  have fin:volume K≠⊤:=measure_Icc_lt_top.ne
  rcases ae_eq_const_or_norm_setIntegral_lt_of_norm_le_const fin le with ae|strict
  · let g:=⨍ s in K,T s
    have eq:EqOn T (fun _=>g) K:=Measure.eqOn_Icc_of_ae_eq volume hp.ne ae cont.continuousOn continuousOn_const
    have mem : (0:ℝ)∈K:=⟨le_rfl,hp.le⟩
    have dc:HasDerivWithinAt T 0 K 0:=(hasDerivWithinAt_const 0 K g).congr eq (eq mem)
    have ud:=uniqueDiffOn_Icc hp 0 mem
    exact (nz ((d.hasDerivWithinAt.derivWithin ud).symm.trans (dc.derivWithin ud))).elim
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_lt_iff₀ hp,mul_one]
    rw [intervalIntegral.integral_of_le hp.le,←integral_Icc_eq_integral_Ioc]
    simpa only [K,Real.volume_real_Icc,sub_zero,max_eq_left hp.le,mul_one] using strict

end MigrationGeometry.RestartDuhamel.ProjectedAngle
#print axioms MigrationGeometry.RestartDuhamel.ProjectedAngle.norm_mean_lt_one
