import SolitonClassification.Sheets.LocalIntersection

/-! # A transverse intersection of the original profile for every nontrivial return label -/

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

namespace Series

structure Return (s : Series) (σ t : ℝ) (l : ℕ → ℕ) (o : ℕ → ℝ) (N r k : ℕ) : Prop where
  turns : s.Many l (elapsedAt (2*k) t)
  angle : Tendsto o atTop (𝓝 (σ*(k*π)))
  matchAngle : ∀ᶠ n in atTop, spin (o n)=1
  positive : 0<N
  closes : s.Closes l o N r
  half : (r:ℝ)/N=1/2 → s.Closes l o 2 1

structure LaunchAt (s : Series) (σ t θ : ℝ) (a d : ℕ → ℝ) : Prop where
  sign : Sign σ
  ratio : 0<t
  zero : Zero θ
  start : s.Sampled d θ
  crest : Tendsto (s.atFrame a d) atTop (𝓝 (initialFrame σ t))

variable {s : Series} {d a b o : ℕ → ℝ} {l m : ℕ → ℕ}
    {σ t θ T β x : ℝ} {k N r : ℕ}

theorem same_rigid {p : Profile} {a b : ℝ} (h : spin b=1) :
    rigid p a=rigid p (a+b) := by
  have y := spin_sub 0 b
  rw [zero_sub,spin_zero,h,mul_one] at y
  rw [rigid,rigid,neg_add,spin_add,y,mul_one]

theorem Return.intersection (v : s.Return σ t l o N r k) (p : s.LaunchAt σ t θ a d)
    (q : s.Many m T) (j : Tendsto b atTop (𝓝 β))
    (u : x∈Ioo (-crest) crest) (e : label x=(r:ℝ)/N) :
    s.Crosses (s.phaseShift (s.nextWave d m) span) (s.nextWave (s.nextWave d m) l) x := by
  apply Isolated.physical (a:=a+b) (b:=a+b+o) _ p.zero
    (v.matchAngle.mono fun n h => same_rigid h)
  by_cases y : (r:ℝ)/N=1/2
  · rw [(label_half x).mp (e.trans y)]
    exact opposite_isolated p.sign p.ratio p.zero p.start p.crest v.turns v.angle (v.half y) q j
  · exact (return_pair p.sign p.ratio p.zero p.start p.crest v.turns v.angle v.positive
      v.closes q j).ordinary u e y

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.Return.intersection
