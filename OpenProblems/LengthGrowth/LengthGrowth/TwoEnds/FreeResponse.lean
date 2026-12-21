import LengthGrowth.TwoEnds.AddWeak

/-! # An unrestricted arm response to the sum of its sector loads -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {f g : Forcing} {p : Time D} {u : Time E} {q v : Time H}

theorem free_response (M : ArmModel a) (m : CenterPair a J K)
    (h : Response (farL a.w + J) η f p q)
    (k : Response (farEven a.w + K) η g u v) :
    Response M.onArm η (f+g) (mergeTime onFree (p,u)) (q+v) := by
  have s := mergeTime_ae onFree p u
  refine ⟨?_,?_,?_⟩
  · filter_upwards [h.real,k.real,s] with t a b d
    intro i
    rw [d,onFree_val,Pi.add_apply,map_add,a,b]
  · filter_upwards [h.rhs,k.rhs,s,data_add f g,Lp.coeFn_add q v] with t a b d e w
    rw [w,Pi.add_apply,a,b,d,e,onFree_op M m]
    abel
  · refine weak_sum ((readJet domain 0).comp_memLp' (Lp.memLp p))
      ((readJet evenDomain 0).comp_memLp' (Lp.memLp u))
      (rate_mem η p q) (rate_mem η u v) h.weak k.weak ?_ ?_
    · filter_upwards [s] with t d
      rw [d,onFree_val]
      rfl
    · filter_upwards [s,Lp.coeFn_add q v] with t d e
      rw [d,onFree_val,Pi.add_apply,smul_add,e,Pi.add_apply,rateFn,rateFn]
      abel

theorem low_sum {U V : ℝ → LowJet} (h : LowTrace p U) (k : LowTrace u V) :
    LowTrace (mergeTime onFree (p,u)) (U+V) := by
  refine ⟨h.1.add k.1,?_⟩
  filter_upwards [h.2,k.2,mergeTime_ae onFree p u] with t a b d
  intro i
  rw [Pi.add_apply,Pi.add_apply,a,b,d,onFree_val]
  rfl

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.free_response
#print axioms LengthGrowth.TwoEnds.low_sum
