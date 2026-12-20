import SolitonClassification.Reflection.HeightSeparation

/-! # A canonical choice independent of local implicit function charts -/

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

def Chosen (j : ℕ) (t : ℝ) (p : Journey) :=
  p.j=j ∧ p.t=t ∧ (∀ x, p.z x=p.z (clip x)) ∧
  ∀ H z, Hits t H j z → dist H (quarterMass t)≤dist p.H (quarterMass t) → H=p.H

theorem Chosen.unique {j : ℕ} {t : ℝ} {p q : Journey}
    (h : Chosen j t p) (k : Chosen j t q) : p=q := by
  rcases p with ⟨m,i,u,H,z,w⟩
  rcases q with ⟨n,l,v,K,f,b⟩
  rcases h with ⟨rfl,rfl,r,e⟩
  rcases k with ⟨rfl,rfl,s,d⟩
  have g : H=K := by
    rcases le_total (dist H (quarterMass v)) (dist K (quarterMass v)) with a|a
    · exact d H z w a
    exact (e K f b a).symm
  subst K
  have a := Sampler.Solves.unique w.solves b.solves region_open field_cd
  have c : z=f := funext fun x => (r x).trans ((a (clip x).property).trans (s x).symm)
  subst f
  rfl

theorem available : Nonempty Journey := by
  obtain ⟨P,_⟩ := half_family
  exact ⟨P 0⟩

def branch (j : ℕ) (t : ℝ) :=
  letI := available
  Classical.epsilon (Chosen j t)

theorem Chosen.canonical {j : ℕ} {t : ℝ} {p : Journey}
    (h : Chosen j t p) : branch j t=p := by
  let _ := available
  exact Chosen.unique (Classical.epsilon_spec (show ∃ q, Chosen j t q from ⟨p,h⟩)) h

end Series

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Series.Chosen.unique
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Series.Chosen.canonical
