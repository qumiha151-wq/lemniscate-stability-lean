import SolitonClassification.Reflection.SupportArcs

/-! # One fixed reflected branch on every compact set with convergence in all parameter derivatives -/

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

namespace Series

def AllOrders {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set ℝ) (f : ℕ → ℝ → E) (y : ℝ → E) :=
  ∀ n : ℕ, TendstoUniformlyOn (fun j => iteratedDeriv n (f j)) (iteratedDeriv n y) atTop K

structure FamilyOn (K : Set ℝ) : Prop where
  physical : ∀ᶠ j in atTop, ∀ t∈K, Smooth j t ∧ Exact (branch j t) j ∧ (branch j t).Primitive
  unique : ∃ r : ℝ, 0<r ∧ ∀ᶠ j in atTop, ∀ t∈K,
    dist (height j t) (quarterMass t)<r ∧ Separated j t r r ∧
    ∀ H z, dist H (quarterMass t)<r → Hits t H j z → H=height j t
  heights : AllOrders K height quarterMass
  pieces : AllOrders K piece referencePiece
  angles : AllOrders K scaled angle

theorem common_family {K : Set ℝ} (k : IsCompact K) (u : K⊆Ioo (0:ℝ) 1) : FamilyOn K := by
  refine ⟨?_,uniform_implicit k u,compact_derivatives k (fun t h => (series (u h)).1),
    compact_derivatives k (fun t h => (series (u h)).2.1),
    compact_derivatives k (fun t h => (series (u h)).2.2)⟩
  apply compact_tail k
  intro a i
  filter_upwards [exact_near (u i),primitive_near (u i)] with x v w
  exact ⟨v.1,v.2,w⟩

theorem on_interval {l r : ℝ} (b : 0<l) (e : r<1) : FamilyOn (Icc l r) :=
  common_family isCompact_Icc (Icc_subset_Ioo b e)

theorem FamilyOn.first {K : Set ℝ} (s : FamilyOn K) :
    ∀ᶠ j in atTop, ∀ t∈K, ∀ {m n : ℕ} (h : RationalTurn (angleOf j t) m n),
      FirstReturn ((branch j t).realize h) j m n := by
  filter_upwards [s.physical] with j v t i m n h
  have w := (branch j t).first (v t i).2.2 h
  rw [(v t i).1.selected.1] at w
  exact w

end Series

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Series.common_family
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Series.on_interval
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Series.FamilyOn.first
