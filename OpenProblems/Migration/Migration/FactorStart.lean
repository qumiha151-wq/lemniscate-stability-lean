import Migration.SupportPhase
import Migration.LabelFinal
import Migration.InitialMeanFourier

noncomputable section
open Finset
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open ExactInitial.Packed GeometricRate
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- All Fourier carriers take the value one at the origin, independently
of the offset at which the binary coefficient table starts. -/
def origin : Table → ℤ × ℤ
  | .entry r i => (r,i)
  | .join _ l r =>
    let a := origin l
    let b := origin r
    (a.1+b.1,a.2+b.2)

theorem origin_value (t : Table) (k : ℤ) :
    t.signal k 0 = ((origin t).1 : ℂ) + ((origin t).2 : ℂ)*Complex.I := by
  induction t generalizing k with
  | entry r i => simp [Table.signal,Table.wave_entry,carrier,origin]
  | join n l r hl hr =>
    unfold Table.signal at hl hr ⊢
    rw [Table.wave_join,hl,hr]
    simp only [origin, Int.cast_add]
    ring

open ExactInitial.Packed.Support

private def q₀ : ℚ := 935370725598350 / 2^50
private def r₀ : ℚ := 759197520266160 / 2^50
private def i₀ : ℚ := 831426320140589 / 2^50

/-- The first twelve terms suffice. Both the Taylor remainder and the
discrepancy of the supplied coefficients cost less than 10⁻⁹ each. -/
private theorem start_estimate :
    ‖Complex.exp ((q₀:ℂ)*Complex.I) - qc (r₀,i₀)‖ ≤ 2/(10:ℝ)^9 := by
  let z := (q₀:ℂ)*Complex.I
  have hn : ‖z‖ = (q₀:ℝ) := by simp [z,q₀]
  have approx := Complex.exp_bound' (x:=z) (n:=12) (by rw [hn]; norm_num [q₀])
  have eq : (∑ m ∈ range 12, z^m / (m.factorial:ℂ)) = qc (taylorQ q₀ 12) :=
    (taylor_cast q₀ 12).symm
  rw [eq,hn] at approx
  have tail : ‖Complex.exp z - qc (taylorQ q₀ 12)‖ ≤ 1/(10:ℝ)^9 := by
    apply approx.trans
    norm_num [q₀,Nat.factorial]
  let s := taylorQ q₀ 12
  have number : |s.1-r₀| + |s.2-i₀| ≤ 1/(10:ℚ)^9 := by decide +kernel
  have dist : ‖qc s - qc (r₀,i₀)‖ ≤ 1/(10:ℝ)^9 := by
    have eqn : qc s - qc (r₀,i₀) = ((s.1-r₀:ℚ):ℂ) + ((s.2-i₀:ℚ):ℂ)*Complex.I := by
      simp only [qc,Rat.cast_sub]
      ring
    rw [eqn]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_I,mul_one]
    have casted : ((|s.1-r₀| + |s.2-i₀|:ℚ):ℝ) ≤ ((1/10^9:ℚ):ℝ) :=
      Rat.cast_le.mpr number
    convert casted using 1 <;> norm_cast
    norm_num
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add tail dist).trans (by norm_num))

theorem table_start (t w : Table) (ht : origin t = (935370725598350,0))
    (hw : origin w = (759197520266160,831426320140589)) :
    ‖w.signal (-64) 0 / (2:ℂ)^50 - direction ((t.signal (-64) 0).re / 2^50)‖ ≤ 1/10^7 := by
  have a : (t.signal (-64) 0).re / 2^50 = (q₀:ℝ) := by
    rw [origin_value,ht]
    norm_num [q₀]
  have b : w.signal (-64) 0 / (2:ℂ)^50 = qc (r₀,i₀) := by
    rw [origin_value,hw]
    norm_num [qc,r₀,i₀]
    ring
  rw [a,b,norm_sub_rev,direction,Complex.ofReal_ratCast]
  exact start_estimate.trans (by norm_num)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.origin_value
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.table_start

