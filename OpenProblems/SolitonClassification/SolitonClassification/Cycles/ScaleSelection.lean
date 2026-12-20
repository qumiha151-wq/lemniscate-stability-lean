import SolitonClassification.Cycles.OrientationLimit

/-! # The axis ratio follows the support type along every compact limit -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror
def Selects (a : ℝ) (p : Profile) :=
  (p.TwoRoots ∧ a=1) ∨ (¬p.TwoRoots ∧ a=target)

theorem stress_lower {p : Profile} {δ : ℝ} (y : δ≤p.minimumStress) (t : ℝ) :
    δ≤p.slow.w t := by
  obtain ⟨_,_,_,k⟩ := p.least_stress
  exact y.trans (k t)

theorem read_selected {p : ℕ → Profile} {Y W : ℝ → ℂ} {L r : ℝ}
    (a : Convergence (fun n => (p n).slow) Y W)
    (e : Ellipse Y W) (l : Tendsto (fun n => (p n).length) atTop (𝓝 L))
    (s : ∀ n, Selects r (p n)) : ratio Y=r := by
  by_cases i : r=1
  · rw [i]
    apply (a.circular_iff e l (fun _ => Profile.lap _) (fun _ => closed_return _)).mpr
    refine Eventually.of_forall fun n => ?_
    rcases s n with j|j
    · exact j.1
    have q := target_sq
    rw [←j.2,i] at q
    norm_num at q
  have y (n) : ¬(p n).TwoRoots ∧ r=target :=
    (s n).resolve_left (fun z => i z.2)
  exact (a.selected_ratio e l (fun _ => Profile.lap _) (fun _ => closed_return _)
    (fun n => (y n).1)).trans (y 0).2.symm

theorem actual_count {p : Profile} {N M : ℕ} (v : Mirror.Counted N M p) :
    p.inflections 0 p.length=2*M/p.H := by
  have w : p.A*p.length=p.c.period := by rw [Profile.length,mul_div_cancel₀ _ p.Ap.ne']
  simp only [Profile.inflections,Profile.normalizedCount,Profile.zerosOn,Profile.arcAt,
    mul_zero,add_zero,w,v.count,Nat.cast_mul,Nat.cast_ofNat]

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.read_selected
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.actual_count
