import SolitonClassification.Sheets.Coincidences

/-! # Transversality of the drawn arcs equals transversality of the original tangents -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
def wedge (z w : ℂ) := (conj z*w).im

theorem wedge_eq (z w : ℂ) : wedge z w=z.re*w.im-z.im*w.re := by
  simp [wedge,sub_eq_add_neg]

theorem wedge_transport (z w u : ℂ) (a b : ℝ) :
    wedge (a • (u*z)) (b • (u*w))=(a*b*‖u‖^2)*wedge z w := by
  unfold wedge
  rw [Complex.real_smul,Complex.real_smul,map_mul,map_mul,Complex.conj_ofReal,
    show (↑a*(conj u*conj z))*(↑b*(u*w))=↑(a*b*‖u‖^2:ℝ)*(conj z*w) by
      push_cast
      rw [←Complex.conj_mul']
      ring,Complex.im_ofReal_mul]

def Transverse (p : Profile) (s t : ℝ) := wedge (p.T s) (p.T t)≠0

def drawn {p : Profile} (g : p.slow.Chart) (a t : ℝ) := draw (frameAt g a t)

theorem transverse_iff {p : Profile} (g : p.slow.Chart) (a s t : ℝ) :
    wedge (deriv (drawn g a) s) (deriv (drawn g a) t)≠0 ↔
      Transverse p (arclength g s) (arclength g t) := by
  unfold drawn Transverse
  rw [(plane_velocity g a s).deriv,(plane_velocity g a t).deriv,wedge_transport]
  have u := g.increasing (g.time s)
  have v := g.increasing (g.time t)
  have h := norm_pos_iff.mpr (rigid_ne p a)
  rw [mul_ne_zero_iff,and_iff_right (by positivity)]
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.transverse_iff
