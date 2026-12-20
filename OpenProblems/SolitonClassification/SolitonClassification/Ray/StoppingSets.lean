import SolitonClassification.Ray.StrictExit

/-! # Closed sign sets for the stopped projection -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Window
variable {X : Type} {u : X → ℝ → ℝ} {a B : ℝ} {R : X → ℝ} {x : X} {t : ℝ}

def side (u : X → ℝ → ℝ) (a B : ℝ) (R : X → ℝ) (K : Set X) (V : Set ℝ) :=
  {x | x∈K ∧ ∃ t, Hit u a B R x t ∧ u x t∈V}

def target (u : X → ℝ → ℝ) (a B : ℝ) (R : X → ℝ) (K : Set X) (goal : ℝ) :=
  {x | x∈K ∧ a≤R x ∧ Safe u a B x (R x) ∧ u x (R x)=goal}

structure Regular [TopologicalSpace X] (u : X → ℝ → ℝ) (a B : ℝ) (R : X → ℝ) (K : Set X) : Prop where
  field : Continuous (Function.uncurry u)
  finish : Continuous R
  compact : IsCompact K
  order : ∀ x∈K, a≤R x
  start : ∀ x∈K, |u x a|<B
  exit : ∀ x∈K, Outward u a B R x

variable [TopologicalSpace X] [T2Space X] {K : Set X} (h : Regular u a B R K)
include h

theorem Regular.side_closed {V : Set ℝ} (v : IsClosed V) : IsClosed (side u a B R K V) := by
  have m := hit_compact h.compact h.field h.finish a B
  have r := ((m.inter_right (v.preimage h.field)).image continuous_fst).isClosed
  convert r using 1
  ext y
  exact ⟨fun ⟨p,t,j,w⟩ => ⟨(y,t),⟨⟨p,j⟩,w⟩,rfl⟩,
    by rintro ⟨⟨z,t⟩,⟨⟨i,w⟩,d⟩,rfl⟩;exact ⟨i,t,w,d⟩⟩

theorem Regular.target_closed (m : ℝ) : IsClosed (target u a B R K m) := by
  have k := continuous_id.prodMk h.finish
  have f := (safe_closed h.field a B).preimage k
  have g := isClosed_eq (h.field.comp k) (continuous_const (y := m))
  convert h.compact.isClosed.inter (f.inter g) using 1
  ext y
  simp only [target,mem_inter_iff,mem_preimage,mem_ofPred_eq,id_eq,Function.comp_apply,
    Function.uncurry]
  tauto

end Window

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Window.Regular.side_closed
#print axioms ClosedSimilarity.Limits.Ray.Window.Regular.target_closed
