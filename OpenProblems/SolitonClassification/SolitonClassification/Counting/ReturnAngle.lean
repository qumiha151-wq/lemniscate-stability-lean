import SolitonClassification.Counting.PairAngle

/-! # Exact opposite-phase limit at the actual return, with no mirror hypothesis. -/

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

variable {s : Series} {d a b o x y : ℕ → ℝ} {l m : ℕ → ℕ}
    {σ t θ T β : ℝ} {k N r : ℕ}

theorem return_angle (v : s.Return σ t l o N r k) (p : s.LaunchAt σ t θ a d)
    (q : s.Many m T) (j : Tendsto b atTop (𝓝 β)) (e : (r:ℝ)/N=1/2)
    (i : Tendsto x atTop (𝓝 0)) (g : Tendsto y atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, s.meet (s.phaseShift (s.nextWave d m) span)
      (s.nextWave (s.nextWave d m) l) n (x n) (y n)) :
    0<angularCoefficient θ (modelEnd σ t T β) ∧
    AngleLimit s (s.phaseShift (s.nextWave d m) span)
      (s.nextWave (s.nextWave d m) l) x y θ (modelEnd σ t T β) := by
  obtain ⟨_,_,_,R,w⟩ := return_passage p.sign p.ratio v.turns v.angle θ
  obtain ⟨_,_,_,G⟩ := passage_exists p.sign p.ratio q j θ
  obtain ⟨_,_,u⟩ := two_windows (z:=initialFrame σ t) p.zero one_pos
  have D := (end_data p.ratio σ T β).1
  obtain ⟨_,_,f⟩ := two_windows p.zero D
  have A := s.next_launch p.start m
  have P := short_stays A (G.target p.start p.crest) D span
  have Q := G.target (s.next_launch p.start l) (R.target p.start p.crest)
  rw [s.advance_add,add_right_comm a o b] at Q
  simp_rw [Nat.add_comm (l _) (m _)] at Q
  have O := G.actual_opening p.start p.crest u f R w (v.half e)
  have F := G.transported_gap p.start p.crest u f R w (v.half e)
  refine ⟨angleConstant_pos (Series.factor_pos D) (model_nonzero p.zero p.sign p.ratio _ _),?_⟩
  apply scaled_angle (a:=a+b) (b:=a+b+o) p.zero _ O (focused_of_second F)
    (v.matchAngle.mono fun n r => same_rigid r) i g h
  exact ⟨⟨p.zero.next,s.launch_change A span,P,D,P.snd_nhds⟩,
    ⟨p.zero,s.next_launch A l,by rwa [s.advance_add],D,P.snd_nhds⟩,opening_gap O P⟩

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.return_angle
