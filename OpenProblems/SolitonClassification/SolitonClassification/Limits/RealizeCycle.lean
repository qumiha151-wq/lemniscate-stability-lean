import SolitonClassification.Limits.RealCycle

/-! # Realize a reduced turn by a single closed traversal -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace ArcData
variable (r : ArcData)

theorem realizes {n : ℕ} {m : ℤ} (i : 0<n) (j : IsCoprime (n:ℤ) m)
    (a : n*r.turn=m*(2*π)) (k : spin (n*r.turn)=1) :
    RealCycle (r.profile i k) n m := by
  obtain ⟨b,c⟩ := r.least_closed a j
  refine ⟨⟨rfl,rfl⟩,r.two_roots i k,r.simple,?_,?_,(r.total n).trans a,r.regular_crossings n,
    r.length/(r.profile i k).A,r.support_period i k,?_,r.minimal_lap i k,?_⟩
  · rw [r.profile_X];exact b
  · rw [r.profile_X];exact c
  · rw [mul_div_cancel₀ _ (r.profile i k).Ap.ne'];rfl
  rw [r.lap_turn];exact a

theorem realize_high {n : ℕ} {m : ℤ} {R : ℝ} (i : 0<n) (j : IsCoprime (n:ℤ) m)
    (a : n*r.turn=m*(2*π)) (b : r.e*R<√2) :
    ∃ p : Profile, R<p.H ∧ RealCycle p n m := by
  have k := spin_integral.mpr ⟨m,a⟩
  refine ⟨r.profile i k,lt_of_lt_of_le ?_ (r.peak_le i k),r.realizes i j a k⟩
  apply lt_of_mul_lt_mul_left _ r.ep.le
  rwa [r.scale]

end ArcData

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.ArcData.realizes
#print axioms ClosedSimilarity.Limits.Branch.ArcData.realize_high
