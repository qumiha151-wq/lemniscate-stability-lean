import SolitonClassification.ArcInverse
import SolitonClassification.ArcLocal

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

theorem recover {w : P} {q : Pair} {p : Data} (e : residual w q=target w p) :
    q.2=flat p.2.1 + p.2.2 • sweep p.1 q.2 := by
  have u : q.1=p := by
    simpa [residual,nonlinear,target] using congrArg Prod.fst e
  have d : q.2-q.1.2.2 • (sweep q.1.1 q.2-w)=flat p.2.1+p.2.2 • w := congrArg Prod.snd e
  rw [u,smul_sub] at d
  rw [sub_sub_eq_add_sub,add_sub_right_comm] at d
  exact sub_eq_iff_eq_add.mp (add_right_cancel d)

/-- Local joint real analyticity in coefficients, initial point and signed time. -/
theorem at_zero (b : B) (x : E) : Good (b,x,0) := by
  let a : Data := (b,x,0)
  let q : Pair := (a,flat x)
  let w := sweep b (flat x)
  have e : target w a=residual w q := by simp [target,residual,q,a]
  have f : ContDiffAt ℝ ω (residual w) q := (residual_smooth w).contDiffAt
  have d := residual_linear (q:=q) rfl w rfl
  have r : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let inv := f.localInverse d r
  have c : ContDiffAt ℝ ω inv (target w a) := by rw [e];exact f.to_localInverse d r
  have s : ∀ᶠ z in 𝓝 (target w a), residual w (inv z)=z := by
    rw [e]
    exact (f.hasStrictFDerivAt' d r).eventually_right_inverse
  refine ⟨fun p => sample 1 (inv (target w p)).2,
    (analytic_sample 1).contDiffAt.comp a (c.comp a (target_smooth w).contDiffAt).snd,?_⟩
  filter_upwards [((target_smooth w).continuous.tendsto a).eventually s] with p hp
  exact solved_reach (recover hp)

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.at_zero
