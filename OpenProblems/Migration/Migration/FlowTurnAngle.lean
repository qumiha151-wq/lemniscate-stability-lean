import Migration.FlowTurnLine

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Turn
namespace Profile
variable (p : Profile) (a : ℝ)

def z := -(p.W a).re / (p.W a).im
def h := (p.W a).im
def offset := p.h a - p.v * Real.arctan (p.z a)

theorem norm : ‖p.W a‖ ^ 2 = p.h a ^ 2 * (1 + p.z a ^ 2) := by
  have e := p.up a
  rw [← Plane.sq,Plane.scal,h,z]
  field_simp
  ring

theorem dz : HasDerivAt p.z (1/(p.h a*‖p.W a‖^2)) a := by
  have w := norm_pos_iff.mpr (p.solidW a)
  have k := p.up a
  convert (Plane.re (p.dw a)).neg.div (Plane.im (p.dw a)) k.ne' using 1 <;> try rfl
  rw [p.speed a,p.dual a]
  simp only [h,Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Pi.neg_apply]
  field_simp
  ring

theorem dh : HasDerivAt p.h (p.v * p.h a / (‖p.W a‖^2)^2) a := by
  have w := norm_pos_iff.mpr (p.solidW a)
  convert Plane.im (p.dw a) using 1 <;> try rfl
  rw [p.speed a,p.dual a]
  simp only [h,Complex.smul_im,smul_eq_mul,Complex.sub_im,Complex.one_im,sub_zero]
  field_simp

theorem affine :
    p.h a = p.offset 0 + p.v * Real.arctan (p.z a) := by
  have d (b : ℝ) : HasDerivAt p.offset 0 b := by
    have m : 0 < p.h b := p.up b
    have n : 0 < 1+p.z b^2 := by positivity
    convert (p.dh b).sub (((Real.hasDerivAt_arctan _).comp b (p.dz b)).const_mul p.v)
      using 1 <;> try rfl
    rw [p.norm b]
    field_simp
    ring
  have h := Plane.fixed d a
  rw [offset] at h
  linarith only [h]

theorem increasing : StrictMono p.z := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(p.dz x).deriv]
  have h : 0 < p.h x := p.up x
  have w := norm_pos_iff.mpr (p.solidW x)
  positivity
end Profile

end Turn

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.Turn.Profile.affine
#print axioms MigrationGeometry.Chart.Turn.Profile.increasing
