import SolitonClassification.MomentAffine
import SolitonClassification.MomentDrift

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Marked
variable (m : Marked)

/-- When curvature is constant, rotation adds no new geometric datum. -/
theorem flat_drift (h : m.FlatBend) (s : ℝ) :
    m.dil * m.along s + m.rot * m.across s = 0 := by
  let k := m.curve.k 0
  have kc : m.curve.k=fun _ => k := funext h
  have z : m.curve.v = fun _ => 0 := by
    funext t
    have a := (m.curve.dk t).deriv
    rw [kc,deriv_const] at a
    exact a.symm
  have f : m.across = fun _ => -(k^3/2) := by
    funext t
    have a := (m.curve.dv t).deriv
    rw [z,deriv_const] at a
    have e := m.flux t
    rw [ClosedUnitFrenetCurve.force,kc,←a] at e
    dsimp only at e
    linarith
  have g (t) : k * m.along t=m.rot := by
    have d := (m.across_rate t).deriv
    rw [f,deriv_const,kc] at d
    exact sub_eq_zero.mp d.symm |>.symm
  have non : k≠0 := by
    intro r
    apply m.curve.no_stationary
    intro t
    rw [m.flux,f,r]
    norm_num
  have eq : m.along=fun _ => m.rot/k := by
    funext t
    exact (eq_div_iff non).mpr ((mul_comm _ _).trans (g t))
  have a := (m.along_rate s).deriv
  rw [eq,deriv_const,kc] at a
  dsimp only at a
  linear_combination (m.along s)*(-a) - (m.across s)*(g s)

theorem pure_circle (h : m.FlatBend) :
    ∃ p : Marked, p.curve=m.curve ∧ p.dil=m.dil ∧ p.rot=0 := by
  let r := m.dil^2+m.rot^2
  have g := m.positive
  have rn : r≠0 := (show 0 < r by unfold r; positivity).ne'
  let u := (m.dil^2*m.vx + m.dil*m.rot*m.vy)/r
  let w := (m.dil^2*m.vy - m.dil*m.rot*m.vx)/r
  suffices e : Fits m.curve m.dil 0 u w from
    ⟨⟨m.curve,m.dil,0,u,w,e⟩,rfl,rfl,rfl⟩
  intro t
  rw [m.curve.positionForce_eq,m.flux,fit_form]
  have l := m.flat_drift h t
  simp only [along,across,ax,ay] at l
  simp only [across,ax,ay,u,w]
  field_simp
  unfold r
  linear_combination -m.rot*l

theorem clean : ∃ n : Marked, n.Reduced ∧ n.curve=m.curve ∧ n.dil=m.dil := by
  by_cases c : m.FlatBend
  · obtain ⟨n,v,w,e⟩ := m.pure_circle c
    exact ⟨n,fun _ => e,v,w⟩
  · exact ⟨m,fun h => (c h).elim,rfl,rfl⟩

end Marked

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Marked.flat_drift
#print axioms ClosedSimilarity.ShapeMoments.Marked.pure_circle
#print axioms ClosedSimilarity.ShapeMoments.Marked.clean
