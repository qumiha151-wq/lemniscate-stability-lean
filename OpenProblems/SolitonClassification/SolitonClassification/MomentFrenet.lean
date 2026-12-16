import SolitonClassification.MomentFields

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

/-- Position form of the similarity equation. All four coefficients
are arbitrary. The assertion of positive dilation is a consequence. -/
def Fits (c : ClosedUnitFrenetCurve) (a r u w : ℝ) : Prop :=
  ∀ s, c.positionForce s = -a*c.normalSupport s-r*c.tangentSupport s+
    u*c.ty s-w*c.tx s

structure Marked where
  curve : ClosedUnitFrenetCurve
  dil : ℝ
  rot : ℝ
  vx : ℝ
  vy : ℝ
  fits : Fits curve dil rot vx vy

namespace Marked
variable (m : Marked)

theorem positive : 0 < m.dil := by
  obtain ⟨g,h⟩ := m.curve.exists_centered_profile_with_curvature m.dil m.rot m.vx m.vy m.fits
  exact g.dilation_pos m.curve.period_pos

def data : Label → ℝ
  | .len => m.curve.period
  | .dil => m.dil
  | .rot => m.rot
  | .dx => m.vx
  | .dy => m.vy

def physical (s : ℝ) : Slot → ℝ
  | .x => m.curve.x s
  | .y => m.curve.y s
  | .tx => m.curve.tx s
  | .ty => m.curve.ty s
  | .k => m.curve.k s
  | .v => m.curve.v s

def travel (t : ℝ) := m.physical (t * m.curve.period)

theorem edge (s : ℝ) :
    last (1/2:ℝ) m.data (m.physical s) = m.curve.w s := by
  have h := m.fits s
  rw [m.curve.positionForce_eq] at h
  simp only [ClosedUnitFrenetCurve.force,ClosedUnitFrenetCurve.normalSupport,
    ClosedUnitFrenetCurve.tangentSupport] at h
  simp only [last,physical,data]
  linarith

theorem system (i : Slot) (s : ℝ) :
    HasDerivAt (fun t => m.physical t i) (field (1/2:ℝ) m.data (m.physical s) i) s := by
  cases i with
  | x => exact m.curve.dx s
  | y => exact m.curve.dy s
  | tx => exact m.curve.dtx s
  | ty => exact m.curve.dty s
  | k => exact m.curve.dk s
  | v =>
    simp only [field,m.edge]
    exact m.curve.dv s

theorem loop : Loop m.data m.travel := by
  refine ⟨m.curve.period_pos,?_,fun _ => m.curve.unit _,?_⟩
  · intro t
    unfold travel
    rw [add_mul,one_mul]
    funext i
    cases i with
    | x => exact m.curve.periodic_x _
    | y => exact m.curve.periodic_y _
    | tx => exact m.curve.periodic_tx _
    | ty => exact m.curve.periodic_ty _
    | k => exact m.curve.periodic_k _
    | v => exact m.curve.periodic_v _
  · intro i t
    have d : HasDerivAt (fun s : ℝ => s*m.curve.period) m.curve.period t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const m.curve.period
    exact (m.system i _).comp t d

def coordinates := samples m.data m.travel
def code : State Key := value m.coordinates

end Marked

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Marked.positive
#print axioms ClosedSimilarity.ShapeMoments.Marked.loop
