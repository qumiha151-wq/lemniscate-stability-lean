import SolitonClassification.Limits.EllipseDrift

/-! # Every noncircular limit of physical returning supports has the selected ratio -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected
namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} (a : Convergence (fun n => (p n).slow) Y W)
    (e : Ellipse Y W) (g : ∀ n, (p n).circuit.slow.Chart)

include a e

theorem drift_selection {δ L : ℝ} (d : 0<δ) (m : ∀ n, δ≤(p n).minimumStress)
    {u : ℕ → ℝ} (l : Tendsto u atTop (𝓝 L))
    (b : ∀ n, (p n).SupportLap (u n))
    (r : ∀ n, ∃ j : ℤ, (p n).totalTurn (u n)=j*π) :
    ratio Y=1 ∨ ratio Y=target := by
  by_cases q : ratio Y=1
  · exact .inl q
  have j : ratio Y∈Ioo (0:ℝ) 1 :=
    ⟨e.ratio_bounds.1,lt_of_le_of_ne e.ratio_bounds.2 q⟩
  obtain ⟨k,i,h⟩ := (a.support_class e l b).resolve_left q
  obtain ⟨σ,f⟩ := e.signed
  have t := e.integral (Profile.trace a) f h
  rw [a.observed_zero e d m l b r,Complex.zero_im] at t
  have w : σ≠0 := by rcases f.1 with v|v <;> rw [v] <;> norm_num
  have c := div_ne_zero w (mul_pos omega0_pos j.1).ne'
  have z : 0<(k:ℝ)*π := mul_pos (by exact_mod_cast (show 0<k from i)) pi_pos
  have u := (mul_eq_zero.mp ((mul_eq_zero.mp t.symm).resolve_left c)).resolve_right z.ne'
  have v := (mul_eq_zero.mp u).resolve_left (amp_pos j).ne'
  exact .inr (selected.unique ⟨j,v⟩ ⟨target_bounds,target_eq⟩)

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.drift_selection
