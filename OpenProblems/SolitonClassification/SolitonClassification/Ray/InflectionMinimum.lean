import SolitonClassification.Ray.SharpSequence
import SolitonClassification.Limits.InflectionFloor

/-! # The least attainable asymptotic inflection ratio, with or without the one-turn constraint -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def limitingCounts (Q : Profile → Prop) : Set ℝ :=
  {b | ∃ P : ℕ → Profile, (∀ n, Q (P n)) ∧
    Tendsto (fun n => (P n).H) atTop atTop ∧
    Tendsto (fun n => (P n).periodInflections) atTop (𝓝 b)}

theorem least_limit {Q : Profile → Prop} (h : ∀ p, PrimitiveOne p → Q p) :
    IsLeast (limitingCounts Q) (√(3*π/8)) := by
  obtain ⟨P,u,_,m,_,v⟩ := primitive_expanders
  refine ⟨⟨P,fun n => h _ (u n),m,v⟩,?_⟩
  rintro b ⟨p,_,a,d⟩
  change kappaStar ≤ b
  by_contra! g
  obtain ⟨s,j,k⟩ := exists_between g
  obtain ⟨H,y⟩ := lower_inflections k
  obtain ⟨n,e,t⟩ := ((a.eventually (eventually_ge_atTop H)).and
    (d.eventually (gt_mem_nhds j))).exists
  exact (y _ e).not_ge t.le

theorem inflection_minimum :
    IsLeast (limitingCounts (fun _ => True)) (√(3*π/8)) ∧
    IsLeast (limitingCounts PrimitiveOne) (√(3*π/8)) :=
  ⟨least_limit (fun _ _ => trivial),least_limit (fun _ h => h)⟩

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.inflection_minimum
