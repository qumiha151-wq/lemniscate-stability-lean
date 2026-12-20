import SolitonClassification.Counting.TotalClock

/-! # A marked zero near peak stress for either orientation and any nondegenerate ellipse -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Counting
open Series

variable {s : Series} {σ δ : ℝ} {Y W : ℝ → ℂ}

theorem initial_angles (s : Series) (d : ℕ → ℝ) :
    ∃ a, ∀ n, s.atFrame a d n=(bodyAt (s.g n) (d n),0) := by
  refine ⟨fun n => (Profile.viewArc (s.g n)).ψ ((s.g n).time (d n)),?_⟩
  intro n
  simp only [atFrame,frameAt,sub_self]

theorem get_launch (d : 0<δ) (h : ∀ n, δ≤(s.p n).minimumStress)
    (a : Convergence (fun n => (s.p n).slow) Y W) (e : Ellipse Y W)
    (k : Ellipse.Signed Y W σ) :
    ∃ b r, s.LaunchAt σ (ratio Y) (-crest) b r := by
  choose r u using fun n => near_exists (s.g n)
  obtain ⟨b,i⟩ := initial_angles s r
  have f : s.Sampled r 0 := Eventually.of_forall fun n => At.of_section (u n).1
  have j := first_vertex a e k s.g (near_limit s.g u d h s.high)
  have q : Tendsto (s.atFrame b r) atTop (𝓝 (initialFrame σ (ratio Y))) :=
    (j.prodMk_nhds tendsto_const_nhds).congr fun n => (i n).symm
  refine ⟨b,s.phaseShift r (-crest),k.1,e.ratio_bounds.1,origin_zero,?_,
    short_stays f q one_pos _⟩
  simpa only [zero_add] using s.launch_change f (-crest)

theorem signed_winding {N : ℕ} {L : ℝ} {p : ℕ → Profile} (i : 0<N)
    (w : ∀ n, |(p n).rotation|=N*(2*π))
    (a : Convergence (fun n => (p n).slow) Y W) (e : Ellipse Y W)
    (l : Tendsto (fun n => (p n).length) atTop (𝓝 L)) (m : EllipseMoments Y W L N)
    (k : Ellipse.Signed Y W σ) :
    ∀ᶠ n in atTop, (p n).rotation=σ*(N*(2*π)) := by
  have g := a.signed_limit e l (fun n => (p n).lap) k
  simp_rw [full_turn,m.turns] at g
  exact sign_stabilizes k.1 (by positivity) w g

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.get_launch
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.signed_winding
