import SolitonClassification.MomentAtlas

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Marked

variable (m : Marked)

/-- Components of the affine velocity vector in a fixed frame. -/
def ax (s : ℝ) := m.dil*m.curve.x s - m.rot*m.curve.y s + m.vx
def ay (s : ℝ) := m.dil*m.curve.y s + m.rot*m.curve.x s + m.vy

/-- The very same vector in the oriented Frenet frame. -/
def along (s : ℝ) := m.ax s*m.curve.tx s + m.ay s*m.curve.ty s
def across (s : ℝ) := -m.ax s*m.curve.ty s + m.ay s*m.curve.tx s

theorem flux (s : ℝ) : m.curve.force s = -m.across s := by
  have h := m.fits s
  rw [m.curve.positionForce_eq] at h
  rw [h]
  simp only [across,ax,ay,ClosedUnitFrenetCurve.normalSupport,ClosedUnitFrenetCurve.tangentSupport]
  ring

theorem ax_rate (s : ℝ) :
    HasDerivAt m.ax (m.dil*m.curve.tx s-m.rot*m.curve.ty s) s :=
  (((m.curve.dx s).const_mul m.dil).sub ((m.curve.dy s).const_mul m.rot)).add_const m.vx

theorem ay_rate (s : ℝ) :
    HasDerivAt m.ay (m.dil*m.curve.ty s+m.rot*m.curve.tx s) s :=
  (((m.curve.dy s).const_mul m.dil).add ((m.curve.dx s).const_mul m.rot)).add_const m.vy

theorem along_rate (s : ℝ) :
    HasDerivAt m.along (m.dil+m.curve.k s*m.across s) s := by
  apply (((m.ax_rate s).mul (m.curve.dtx s)).add
    ((m.ay_rate s).mul (m.curve.dty s))).congr_deriv
  simp only [across]
  linear_combination m.dil * (m.curve.unit s)

theorem across_rate (s : ℝ) :
    HasDerivAt m.across (m.rot-m.curve.k s*m.along s) s := by
  apply (((m.ax_rate s).neg.mul (m.curve.dty s)).add
    ((m.ay_rate s).mul (m.curve.dtx s))).congr_deriv
  simp only [along,Pi.neg_apply]
  linear_combination m.rot * (m.curve.unit s)

theorem along_cont : Continuous m.along :=
  continuous_iff_continuousAt.mpr fun s => (m.along_rate s).continuousAt

theorem across_cont : Continuous m.across :=
  continuous_iff_continuousAt.mpr fun s => (m.across_rate s).continuousAt

theorem along_period : Function.Periodic m.along m.curve.period := by
  intro s
  simp only [along,ax,ay,m.curve.periodic_x s,m.curve.periodic_y s,
    m.curve.periodic_tx s,m.curve.periodic_ty s]

theorem across_period : Function.Periodic m.across m.curve.period := by
  intro s
  simp only [across,ax,ay,m.curve.periodic_x s,m.curve.periodic_y s,
    m.curve.periodic_tx s,m.curve.periodic_ty s]

end Marked

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Marked.flux
#print axioms ClosedSimilarity.ShapeMoments.Marked.along_rate
#print axioms ClosedSimilarity.ShapeMoments.Marked.across_rate
