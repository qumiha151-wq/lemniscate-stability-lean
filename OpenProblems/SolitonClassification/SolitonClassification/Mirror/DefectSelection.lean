import SolitonClassification.Mirror.SimpleMark

/-! # Solving the physical fifth-coordinate endpoint equation for all four markings -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

variable {σ a : ℝ} {n N : ℕ} {g : Heights} {Z : Pieces} (h : Sign σ)
include h

theorem Chart.top (k : Chart σ n N g Z a) :
    EqOn (slice (Z a) ⊤) (model σ a (elapsedAt n a)) (Icc 0 1) := by
  have w := (k.hit ⊤ le_top).solves
  rw [k.limit] at w
  exact model_unique h k.pos w

theorem Chart.at_end (k : Chart σ n N g Z a) :
    slice (Z a) ⊤ 1=orient σ (endpoint n a) := by
  rw [k.top h (right_mem_Icc.mpr zero_le_one),model_end,signedOrbit,at_axis k.pos]

omit h in
def reading (Z : Pieces) (t : ℝ) := last getJ (Z t)

theorem Chart.read (k : Chart σ n N g Z a) : reading Z a ⊤=shift σ n a := by
  rw [reading,last_eq,k.at_end h];rfl

theorem Patch.second (d : Patch σ n N g Z a) (i : Axis a) (b : 0<n) :
    ∃ (u : Data ℝ) (r : ℝ), 0<r ∧ u ⊤=a ∧ ∀ᶠ j : ℕ in atTop,
      reading Z (u j) j=0 ∧ ∀ t∈Metric.ball a r, reading Z t j=0 → t=u j := by
  let F (v : ℝ × ℝ) := reading Z v.2
  have c : ∀ᶠ v in 𝓝 ((0:ℝ),a), ContDiffAt ℝ ∞ F v := by
    filter_upwards [(continuous_snd.tendsto ((0:ℝ),a)).eventually d.smooth] with v l
    exact (last getJ).contDiff.contDiffAt.comp _ (l.smooth.comp _ contDiffAt_snd)
  have y := shift_simple i h b
  have w : Shooting.slope F 0 a ⊤≠0 := Shooting.simple c.self_of_nhds
    (d.smooth.mono fun _ e => e.read h) (differentiableAt_of_deriv_ne_zero y).hasDerivAt y
  obtain ⟨M,G,r,k,v,x,e,p⟩ := Shooting.fixed (T:=0) c w
    ((d.smooth.self_of_nhds.read h).trans (shift_zero i σ n))
  refine ⟨G 0,r,v,e,?_⟩
  filter_upwards [eventually_ge_atTop M] with j t
  have q := p.self_of_nhds.2 j (by exact_mod_cast t)
  exact ⟨q.equation,fun _ b o => (q.unique x b o).symm⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Chart.at_end
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Patch.second
