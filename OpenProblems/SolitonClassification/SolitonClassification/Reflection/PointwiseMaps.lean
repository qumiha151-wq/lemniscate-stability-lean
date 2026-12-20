import SolitonClassification.Reflection.VolterraInverse

/-! # Pointwise composition on compact domains and its linearization -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Pointwise

variable {X E F : Type} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def domain (X : Type) [TopologicalSpace X] (U : Set E) : Set C(X,E) :=
  {z | range z ⊆ U}

omit [NormedSpace ℝ E] in
theorem domain_open {U : Set E} (h : IsOpen U) : IsOpen (domain X U) :=
  ContinuousMap.isOpen_setOfPred_range_subset h

open Classical in
def post (f : E → F) (z : C(X,E)) : C(X,F) :=
  if h : Continuous (f ∘ z) then ⟨_,h⟩ else 0

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [CompactSpace X] in
theorem post_apply {U : Set E} {f : E → F} (c : ContinuousOn f U)
    {z : C(X,E)} (h : z∈domain X U) (x : X) : post f z x=f (z x) := by
  rw [post,dif_pos (c.comp_continuous z.continuous (fun y => h (mem_range_self y)))]
  rfl

def act (D : C(X,E →L[ℝ] F)) : C(X,E) →L[ℝ] C(X,F) :=
  LinearMap.mkContinuous
    { toFun z := ⟨fun x => D x (z x),D.continuous.clm_apply z.continuous⟩
      map_add' f g := by ext x;simp
      map_smul' r f := by ext x;simp } ‖D‖
    (fun z => by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro x
      exact ((D x).le_of_opNorm_le_of_le (D.norm_coe_le_norm x) (z.norm_coe_le_norm x)))

theorem act_apply (D : C(X,E →L[ℝ] F)) (z : C(X,E)) (x : X) :
    act D z x=D x (z x) := rfl

def action : C(X,E →L[ℝ] F) →L[ℝ] C(X,E) →L[ℝ] C(X,F) :=
  LinearMap.mkContinuous
    { toFun := act (E:=E) (F:=F) (X:=X)
      map_add' f g := by ext z x;rfl
      map_smul' r f := by ext z x;rfl } 1
    (fun D => by
      rw [one_mul]
      change ‖act D‖≤‖D‖
      apply (act D).opNorm_le_bound (norm_nonneg D)
      intro z
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro x
      exact ((D x).le_of_opNorm_le_of_le (D.norm_coe_le_norm x) (z.norm_coe_le_norm x)))

end Pointwise

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Pointwise.post_apply
#print axioms ClosedSimilarity.Limits.Selected.Family.Pointwise.act_apply
#print axioms ClosedSimilarity.Limits.Selected.Family.Pointwise.action
