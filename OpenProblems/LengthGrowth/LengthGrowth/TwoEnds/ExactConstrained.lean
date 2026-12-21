import LengthGrowth.TwoEnds.FixedBounds
import LengthGrowth.TwoEnds.PairedSolution

/-! # Constrained inversion of the actual truncated operator -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Join Corrector
open Real
open LengthGrowth.Inflections
namespace Closing

variable {a : Profile} {m l R D C : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

variable {w η A B M N : ℝ} {ψ φ : ℝ → ℝ}

variable {K : ArmModel a}

open Cut
variable {P Q : ℝ → ℝ → Loads → PairFields → Prop}

theorem UniformConstrained.shift (h : UniformConstrained a η P) (j : SmallShift P Q) :
    UniformConstrained a η Q := by
  obtain ⟨N,C,n,c,r⟩ := h
  obtain ⟨K,_,q⟩ := j
  have z : Tendsto (fun R => K * damp R * C) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (damp_zero.const_mul K).mul_const C
  obtain ⟨R,b,e⟩ := ((eventually_ge_atTop N).and
    (z.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))).exists
  refine ⟨R,2*C,n.trans b,by positivity,fun l m hl hm f k => ?_⟩
  obtain ⟨U⟩ := r l m (b.trans hl) (b.trans hm) f k
  obtain ⟨T,u,y⟩ := q R (by linarith) l m hl hm
  exact U.transfer T c ((mul_le_mul_of_nonneg_right u c).trans e.le) y

theorem exact_constrained (h : Matching.Front a) {ε : ℝ} (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧ UniformConstrained a η (TruncatedLaw a) := by
  obtain ⟨K⟩ := arm_model h
  obtain ⟨η,r,s,k,v⟩ := constrained_reference K h e
  exact ⟨η,r,s,k,v.shift (change_shift K h)⟩

theorem Constrained.solves (U : Constrained a n l m η C (TruncatedLaw a l m))
    {g : Loads} (r : RealPair g) (h : Targets) :
    Solves a l m η g (U.S (g,h)) :=
  ⟨U.regular _,(U.law g h).1.equality (U.regular _).right r.right,
    (U.law g h).2.equality (U.regular _).left r.left⟩

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.UniformConstrained.shift
#print axioms LengthGrowth.TwoEnds.Closing.exact_constrained
#print axioms LengthGrowth.TwoEnds.Closing.Constrained.solves
