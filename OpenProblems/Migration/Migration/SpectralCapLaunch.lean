import Migration.SpectralCapOrigin

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed ExactInitial.Packed.Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open ExactInitial Seed
set_option exponentiation.threshold 512

def rowOf (m : Mode) : Support.Row :=
  (m.1,m.2.1*2^236,-m.2.2*2^236)

theorem encoding : origin.rows 1 =
    (1,0,2*Fine.fundamental)::(Seed.data.tail.map rowOf) := by decide +kernel

theorem rest (v : List Mode) (x : ℝ) :
    2*((((v.map rowOf).map (fun r => signalRow r x)).sum:ℂ).re)/(unit:ℝ) =
    series v x / 2^20 := by
  induction v with
  | nil => simp [series]
  | cons z v h =>
    obtain ⟨k,c,s⟩ := z
    rw [List.map_cons,List.map_cons,List.sum_cons,Complex.add_re,mul_add,add_div,h]
    change _ = ((c:ℝ)*Real.cos (k*x)+(s:ℝ)*Real.sin (k*x) + series v x) / 2^20
    rw [add_div _ (series v x)]
    simp only [rowOf,signalRow,carrier_trig,Int.cast_mul,Int.cast_natCast,Int.cast_neg,
      Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_im,
      Complex.I_re,Complex.I_im,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,unit]
    norm_num [Complex.mul_re,Complex.mul_im]
    ring

theorem start (x : ℝ) :
    realPart origin x / unit = perturb wave Fine.alpha x := by
  have d : Seed.data = (1,0,-2110903)::Seed.data.tail := by decide +kernel
  have a : origin.signal 1 x = ((origin.rows 1).map (fun r=>signalRow r x)).sum := rfl
  rw [realPart,a,encoding,List.map_cons,List.sum_cons,Complex.add_re,mul_add,add_div,rest,
    perturb,wave,d]
  simp only [series,List.map_cons,List.sum_cons,List.tail_cons]
  norm_num [signalRow,carrier_trig,Complex.mul_re,Complex.mul_im,unit,Fine.alpha,
    Fine.fundamental,Fine.numer]
  rw [←Complex.ofReal_sin,Complex.ofReal_re]
  ring

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.encoding
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.start
