import SolitonClassification.Limits.LatticeCount
import SolitonClassification.Limits.StressWindow

/-! # Finite counts with an additive interval error -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def countError (Z : Set ℝ) (α : ℝ) (f : ℝ → ℝ) (s t b : ℝ) :=
  (Ico s t ∩ Z).Finite ∧ |α^3*(Ico s t ∩ Z).ncard-(f t-f s)|≤b

theorem count_estimate (Z : Set ℝ) (α : ℝ) (f : ℝ → ℝ) :
    ArcEstimate (countError Z α f) := by
  refine ⟨fun x => by simp [countError],?_,fun _ _ _ _ _ h l => ⟨h.1,h.2.trans l⟩⟩
  intro s x t b d i j h l
  have u : Ico s t ∩ Z=Ico s x ∩ Z ∪ Ico x t ∩ Z := by
    rw [←Ico_union_Ico_eq_Ico i j,union_inter_distrib_right]
  have v : Disjoint (Ico s x ∩ Z) (Ico x t ∩ Z) :=
    disjoint_left.mpr fun _ p q => p.1.2.not_ge q.1.1
  unfold countError
  rw [u,ncard_union_eq v h.1 l.1,Nat.cast_add]
  refine ⟨h.1.union l.1,abs_le.mpr ?_⟩
  have m := abs_le.mp h.2
  have n := abs_le.mp l.2
  constructor <;> linarith

/-- Includes every simple root, allows any choice among the multiple roots. -/
structure RootChoice (z : Motion) (Z : Set ℝ) : Prop where
  zero : ∀ x∈Z, z.K x=0
  simple : ∀ x, z.K x=0 → z.J x≠0 → x∈Z

theorem RootChoice.strong {z : Motion} {Z : Set ℝ} (a : RootChoice z Z) {x : ℝ}
    (m : 0<z.w x) : x∈Z ↔ z.K x=0 := by
  refine ⟨a.zero x,fun i => a.simple x i ?_⟩
  intro j
  have u := z.w_sq x
  rw [i,j] at u
  nlinarith

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.count_estimate
#print axioms ClosedSimilarity.Limits.RootChoice.strong
