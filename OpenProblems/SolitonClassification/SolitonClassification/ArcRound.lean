import SolitonClassification.ArcBends
import SolitonClassification.ArcAnchor

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {m : Marked}

/-- The equilibrium test retains the redundant angular rate for now. -/
def equilibrium (p : Signature) :=
  p 4= -(p 2^3/2) ∧ p 1=p 2*p 3 ∧ p 2^4=2

theorem flat_iff_v : m.FlatBend ↔ ∀ s, m.curve.v s=0 := by
  constructor
  · intro h s
    have c : m.curve.k=fun _ => m.curve.k 0 := funext h
    have d := (m.curve.dk s).deriv
    rw [c,deriv_const] at d
    exact d.symm
  · intro z s
    exact is_const_of_deriv_eq_zero
      (show Differentiable ℝ m.curve.k from fun s => (m.curve.dk s).differentiableAt)
      (fun s => (m.curve.dk s).deriv.trans (z s)) s 0

theorem intrinsic_circle (a : m.Anchored) (c : m.FlatBend) :
    equilibrium m.signature ∧ m.TopAt 0 := by
  have v : m.curve.v=fun _ => 0 := funext (flat_iff_v.mp c)
  have f : m.across=fun _ => -(m.curve.k 0^3/2) := by
    funext t
    have d := (m.v_rate t).deriv
    rw [v,deriv_const,c t] at d
    linarith
  have g : m.along=fun _ => m.along 0 := by
    funext t
    have d := m.flat_drift c t
    have u := m.flat_drift c 0
    rw [f,a.scale] at d u
    linarith
  have w := (m.across_rate 0).deriv
  have r := (m.along_rate 0).deriv
  rw [f,deriv_const,a.drift.1] at w
  rw [g,deriv_const,a.scale,f] at r
  constructor
  · change m.vy= -(m.curve.k 0^3/2) ∧ m.rot=m.curve.k 0*m.vx ∧ m.curve.k 0^4=2
    exact ⟨a.drift.2.symm.trans (congrFun f 0),by linarith,by linarith⟩
  · intro t
    rw [c t,g,f]
    exact ⟨le_rfl,fun _ => ⟨le_rfl,fun _ => le_rfl⟩⟩

theorem equilibrium_iff (a : m.Anchored) : equilibrium m.signature ↔ m.FlatBend := by
  refine ⟨fun e => ?_,fun h => (intrinsic_circle a h).1⟩
  by_contra n
  have d := Marked.size_of_length a (fun h => (n h).elim) (le_refl m.curve.period)
  change m.vy= -(m.curve.k 0^3/2) ∧ m.rot=m.curve.k 0*m.vx ∧ m.curve.k 0^4=2 at e
  have v : second m 0=0 := by rw [second,a.drift.2,e.1];ring
  have u : (derivativeJet d).vanish 0 := by
    refine ⟨a.stationary,v,?_,?_⟩
    · change m.jerk 0=0
      rw [Marked.jerk,a.drift.1,a.stationary,e.2.1]
      ring
    · change fourth m 0=0
      rw [fourth,v,a.stationary,a.scale]
      linear_combination -m.curve.k 0/2*e.2.2
  exact n (flat_iff_v.mpr ((derivativeJet d).all_zero u))

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.flat_iff_v
#print axioms ClosedSimilarity.ShapeMoments.Shooting.intrinsic_circle
#print axioms ClosedSimilarity.ShapeMoments.Shooting.equilibrium_iff
