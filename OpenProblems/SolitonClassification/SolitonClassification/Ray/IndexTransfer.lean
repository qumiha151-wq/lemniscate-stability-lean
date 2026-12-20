import SolitonClassification.Ray.CountConversion

/-! # From the arclength law to the integer estimate, including multiple roots -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Trip

variable {L q c : ℝ} (p : Trip L q c)

def periodSet (Z : Set ℝ) := p.profile.zerosOn 0 p.profile.length Z
def N₀ := (p.periodSet (crossings p.profile.c.k)).ncard

theorem normalized : p.profile.periodInflections = (p.N₀:ℝ)/p.profile.H := rfl

theorem window (Z : Set ℝ) :
    p.periodSet Z = Ico p.profile.o (p.profile.o+p.length) ∩ Z := by
  unfold periodSet Profile.zerosOn
  rw [Profile.arcAt,Profile.arcAt,mul_zero,add_zero,Profile.length,
    mul_div_cancel₀ _ p.profile.Ap.ne']
  rfl

theorem index_transfer {C B T : ℝ} (b : 1 ≤ B)
    (j : p.profile.H ≤ B*p.z.R^6) (k : p.profile.length ≤ T) (d : 0 ≤ C)
    (v : initialCost L ≤ p.z.R)
    (law : p.profile.ArcLaw C 0 p.profile.length) {Z : Set ℝ}
    (i : crossings p.profile.c.k ⊆ Z) (a : Z ⊆ {s|p.profile.c.k s=0}) :
    (p.periodSet Z).Finite ∧
    |((p.periodSet Z).ncard:ℝ)-4*p.n| ≤ (C*(1+B*T)+rateCost q/cycle)*p.z.R^4 := by
  obtain ⟨h,y⟩ := law.count Z i a
  have g := count_transfer p.profile.Hp b j p.z.passage.one p.profile.length_pos.le k d y
  have m := p.four_waves v
  rw [← sub_mul,abs_mul,abs_of_pos cycle_pos,← le_div_iff₀ cycle_pos] at m
  refine ⟨h,?_⟩
  unfold periodSet
  apply (abs_sub_le _ (p.profile.arcFrequency 0 p.profile.length*p.profile.H) _).trans
  exact (add_le_add g m).trans_eq (by ring)

end Trip

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.index_transfer
