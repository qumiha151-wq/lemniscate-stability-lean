import SolitonClassification.Reflection.CountedShift

/-! # Sharpness at the unique minimum and the prescribed stress ratio theorem -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Axes

structure Attains (a d : ℝ) (X : ℕ → Profile) (M N : ℕ → ℕ) : Prop where
  high : Tendsto (fun j => (X j).H) atTop atTop
  stresses : Tendsto (fun j => (X j).minimumStress) atTop (𝓝 (a^2))
  unbounded : Tendsto N atTop atTop
  turns : Tendsto (departure M N) atTop (𝓝 d)
  density : Tendsto (fun j : ℕ => (j:ℝ)^2/N j) atTop (𝓝 |d|)
  geometric : ∀ᶠ j in atTop, FirstReturn (X j) j (M j) (N j) ∧ ¬(X j).TwoRoots ∧
    j≤N j ∧ (N j=2*M j+1 ∨ 2*M j=N j+1)

theorem prescribed {a : ℝ} (i : a∈Ioo (0:ℝ) 1) :
    ∃ (P : ℕ → Journey) (X : ℕ → Profile) (M N : ℕ → ℕ),
      Laps a P M N X ∧ Attains a (angle a) X M N := by
  obtain ⟨P,M,N,X,s,k,b,u⟩ := all_ratios i
  obtain ⟨r,v⟩ := spacing s k (u.mono fun _ l => l.2)
  refine ⟨P,X,M,N,s,s.peak,s.stress,b,r,v,?_⟩
  filter_upwards [s.first_nonshort,u] with j p c
  exact ⟨p.1,p.2,c⟩

theorem sharp :
    ∃ a∈Ioo (0:ℝ) 1, angle a=bottom ∧ (∀ t : ℝ, bottom≤angle t) ∧
      ∃ (X : ℕ → Profile) (M N : ℕ → ℕ), Attains a bottom X M N := by
  obtain ⟨a,⟨i,k⟩,_⟩ := minimum
  obtain ⟨_,X,M,N,_,v⟩ := prescribed i
  rw [k] at v
  refine ⟨a,i,k,fun t => ?_,X,M,N,v⟩
  have w := slope_pos
  have e := K_pos
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((angle_square t).symm ▸ (show 0≤K*tilt t^2 by positivity)) (show 0<4*slope by positivity))

end Axes

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Axes.prescribed
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Axes.sharp
