import SolitonClassification.Limits.ConstantAxes
import SolitonClassification.Limits.MultiplePeriod

/-! # A circle limit determines the whole averaged phase state -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {x : ℝ}
  (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem load_limit (i : 0<‖W x‖) :
    Tendsto (fun v => (((p v.1).along v.2:ℂ)+((p v.1).across v.2:ℂ)*Complex.I))
      (focus x) (𝓝 (Y x*conj (axis W x))) := by
  have m : Tendsto (fun v => (p v.1).D) (focus x) (𝓝 1) := a.gen.comp tendsto_fst
  have j := (m.mul (a.pos x)).mul (a.direction i).star
  rw [one_mul] at j
  exact j.congr' ((a.pos_norm i).mono fun _ h => (Profile.load_eq_frame _ h).symm)

theorem circle_state (e : Ellipse Y W) (h : ratio Y=1) :
    ∃ q : ℝ, q^2=3*γ ∧ ∀ x,
      Tendsto (fun v => Phased.state (p v.1) v.2) (focus x) (𝓝 (Phased.circle q)) := by
  obtain ⟨q,k,g⟩ := e.circle_load h
  refine ⟨q,k,fun x => ?_⟩
  have m : Tendsto (fun v => (p v.1).D) (focus x) (𝓝 1) := a.gen.comp tendsto_fst
  have j := a.load_limit (e.2.2.2.2.2.2 x).1
  have w := a.norm x
  rw [e.circle_weight h] at w
  rw [g] at j
  have y := (Complex.continuous_re.tendsto _).comp j
  have z := (Complex.continuous_im.tendsto _).comp j
  have r := (Complex.continuous_re.tendsto _).comp m
  have s := (Complex.continuous_im.tendsto _).comp m
  simp [Function.comp_def,Profile.D] at y z r s
  exact y.prodMk_nhds (z.prodMk_nhds (w.prodMk_nhds (r.prodMk_nhds s)))

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.circle_state
