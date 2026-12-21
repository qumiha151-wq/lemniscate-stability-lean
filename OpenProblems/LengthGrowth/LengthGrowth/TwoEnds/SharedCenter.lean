import LengthGrowth.TwoEnds.FreeResponse

/-! # A single center operator for both outward coordinates -/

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

variable (M : ArmModel a) (c : Chart (farL a.w + J) η) (b : Chart (farEven a.w + K) η)

def sharedSpace : Loads →L[ℝ] Time Free :=
  ((mergeTime onFree).restrictScalars ℝ).comp
    ((c.P.comp halfDifference).prod (b.P.comp halfTotal))

def sharedRate : Loads →L[ℝ] Time H :=
  c.Q.comp halfDifference + b.Q.comp halfTotal

def sharedTrace (t : ℝ) : Loads →L[ℝ] LowJet :=
  (c.U t).comp halfDifference + (b.U t).comp halfTotal

theorem shared_response (m : CenterPair a J K) (g : Loads) :
    Response M.onArm η (realLoad g.1) (sharedSpace c b g) (sharedRate c b g) := by
  have e : realLoad g.1 = realLoad (halfDifference g) + realLoad (halfTotal g) := by
    rw [← map_add,add_comm,loads_add]
  rw [e]
  exact free_response M m (c.eq _) (b.eq _)

theorem shared_trace (g : Loads) : LowTrace (sharedSpace c b g) (fun t => sharedTrace c b t g) :=
  low_sum (c.trace (halfDifference g)) (b.trace (halfTotal g))

theorem shared_boundary (g : Loads) :
    ∀ᵐ t ∂volume, Transmits (sharedSpace c b g t).val (sharedSpace c b g.swap t).val := by
  let o := c.P (halfDifference g)
  let e := b.P (halfTotal g)
  have h : sharedSpace c b g.swap = mergeTime onFree (-o,e) := by
    change mergeTime onFree (c.P (halfDifference g.swap),b.P (halfTotal g.swap)) = _
    rw [(swapped_inputs g).1,(swapped_inputs g).2,map_neg]
  rw [h]
  filter_upwards [mergeTime_ae onFree o e,mergeTime_ae onFree (-o) e,Lp.coeFn_neg o] with t v u d
  change Transmits (mergeTime onFree (o,e) t).val _
  rw [v,u,d,Pi.neg_apply]
  exact onFree_boundary _ _

theorem shared_trace_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖sharedTrace c b t‖ ≤ C := by
  refine ⟨(‖c.Q‖ + (1+|η|)*‖c.P‖) * ‖halfDifference‖ +
    (‖b.Q‖ + (1+|η|)*‖b.P‖) * ‖halfTotal‖,by positivity,fun t => ?_⟩
  unfold sharedTrace
  exact (norm_add_le _ _).trans (add_le_add
    (((c.U t).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right (c.bound t) (norm_nonneg _)))
    (((b.U t).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right (b.bound t) (norm_nonneg _))))

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.shared_response
#print axioms LengthGrowth.TwoEnds.shared_trace
#print axioms LengthGrowth.TwoEnds.shared_boundary
#print axioms LengthGrowth.TwoEnds.shared_trace_bound
