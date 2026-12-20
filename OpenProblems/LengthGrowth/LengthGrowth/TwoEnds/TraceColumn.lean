import LengthGrowth.TwoEnds.EvenTerms

/-! # The missing rank-one column factors through a single Sobolev trace -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge Quarter Matching
variable {a : Profile}

def traceColumn (a : Profile) (d : E) (s : ℝ) : ℂ :=
  (a.p s : ℂ) * (Complex.ofReal (-a.p 0) * centerValue d)

theorem even_trace (h : Matching.Front a) : EvenTerm (traceColumn a) := by
  let L := fun _ : ℝ => ContinuousLinearMap.id ℂ ℂ
  obtain ⟨_,e⟩ := h.p_decay
  obtain ⟨P,c,hP⟩ := weighted_compact (L := L) continuous_const
    (fun _ => ContinuousLinearMap.norm_id_le.trans (by norm_num)) a.smooth.2.1.continuous e
  let N := Complex.ofReal (-a.p 0) • centerValue
  let T := P.comp N
  have b (d : E) : ‖T d‖ ≤ (‖P‖ * ‖Complex.ofReal (-a.p 0)‖) * low d := by
    refine (P.le_opNorm (N d)).trans ?_
    change ‖P‖ * ‖Complex.ofReal (-a.p 0) * centerValue d‖ ≤ _
    rw [norm_mul,mul_assoc]
    gcongr
    exact centerValue_bound d
  have j (d : E) : ⇑(T d) =ᵐ[half] traceColumn a d := hP (N d)
  refine ⟨T,c.comp_clm N,⟨_,by positivity,b⟩,j,fun d => ?_⟩
  apply Lp.ext
  filter_upwards [realH_ae (T d),j d,j (realE d)] with s p q r
  simp only [p,q,r,traceColumn,centerValue_real,project_mul]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.even_trace
