import LengthGrowth.ActualFlow.OdeTracePeriodic
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A smooth periodic scalar field gives orientation-preserving
diffeomorphisms whose lifts commute with period translations. -/

noncomputable section
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Rows.Join

variable {V Z : ℝ → ℝ → ℝ} {p : ℝ}

theorem OdeTrace.diffeo (h : OdeTrace V Z) (hv : ∀ n, OdeSpace n V)
    (hp : 0 < p) (hV : ∀ t, Function.Periodic (V t) p) (t : ℝ) :
    ∃ e : ℝ ≃ₜ ℝ, ⇑e = Z t ∧ ContDiff ℝ ∞ (e : ℝ → ℝ) ∧
      ContDiff ℝ ∞ (e.symm : ℝ → ℝ) ∧ (∀ x, 0 < deriv e x) ∧
      (∀ x, e (x+p) = e x + p) := by
  let E : ℝ ≃o ℝ :=
    { toEquiv := Equiv.ofBijective (Z t) (h.bijective (hv 1) hp hV t)
      map_rel_iff' := (h.strictMono (hv 1) t).le_iff_le }
  let e := E.toHomeomorph
  have he : ContDiff ℝ ∞ (e : ℝ → ℝ) := h.smooth hv t
  obtain ⟨D,hd,hD⟩ := (hv 1).step
  have hpos : ∀ x, 0 < deriv e x := h.jacobian_pos hD.base hd t
  refine ⟨e,rfl,he,?_,hpos,h.shift (odeData_of_periodic (hv 1) hp hV) hV t⟩
  exact e.contDiff_symm_deriv (fun x => (hpos x).ne')
    (fun x => (he.differentiable (by simp) x).hasDerivAt) he

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.OdeTrace.diffeo

