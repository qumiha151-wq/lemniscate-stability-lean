import Migration.TargetPhase

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Finset

private def q0 : ℚ := -91/128
private def r0 : ℚ := 3412604638203473/2^52
private def i0 : ℚ := -2938798936124042/2^52

private theorem start_approx :
    ‖direction (wave 0)-qc (r0,i0)‖≤2/(10:ℝ)^12 := by
  let z:ℂ:=(q0:ℂ)*Complex.I
  have e : direction (wave 0)=Complex.exp z := by
    unfold GeometricRate.direction z
    rw [wave_origin]
    change Complex.exp (((q0:ℝ):ℂ)*Complex.I) = _
    norm_cast
  have hn : ‖z‖= -(q0:ℝ) := by
    norm_num [z,q0]
  have approx := Complex.exp_bound' (x:=z) (n:=26) (by rw [hn];norm_num [q0])
  have eq : (∑m∈range 26,z^m/(m.factorial:ℂ))=qc (taylorQ q0 26) :=
    (taylor_cast q0 26).symm
  rw [eq,hn] at approx
  have tail : ‖Complex.exp z-qc (taylorQ q0 26)‖≤1/(10:ℝ)^15 := by
    apply approx.trans
    norm_num [q0,Nat.factorial]
  have number :
      |(taylorQ q0 26).1-r0|+|(taylorQ q0 26).2-i0|≤1999/(10:ℚ)^15 := by
    decide +kernel
  have dist : ‖qc (taylorQ q0 26)-qc (r0,i0)‖≤1999/(10:ℝ)^15 := by
    let s:=taylorQ q0 26
    have eqn : qc s-qc (r0,i0)=((s.1-r0:ℚ):ℂ)+((s.2-i0:ℚ):ℂ)*Complex.I := by
      simp only [qc,Rat.cast_sub];ring
    change ‖qc s-qc (r0,i0)‖≤_
    rw [eqn]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_I,mul_one]
    have casted : ((|s.1-r0|+|s.2-i0|:ℚ):ℝ)≤((1999/10^15:ℚ):ℝ) :=
      Rat.cast_le.mpr number
    convert casted using 1 <;> norm_cast
    norm_num
  rw [e]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add tail dist).trans (by norm_num))


set_option maxRecDepth 32768 in
private theorem origin_sum : moment false (-144) tan = (3412604638203473,-2938798936124042) :=
  by decide +kernel

theorem initial_distance : ‖model 0-direction (wave 0)‖ ≤ 1/10^9 := by
  have eq : model 0 = qc (r0,i0) := by
    change tan.signal (-144) 0/(2:ℂ)^52=_
    rw [at_origin,origin_sum]
    norm_num [r0,i0,zpair,qc]
    ring
  rw [eq,norm_sub_rev]
  exact start_approx.trans (by norm_num)

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.initial_distance
