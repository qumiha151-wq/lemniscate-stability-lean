import SolitonClassification.Paired.Centers

/-! # Rigidity up to translation and the energy gap -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Endpoint
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Paired

/-- A prescribed center need not be a point of the curve a priori.
The endpoint data are outputs. -/
theorem paired_centered (C : ClosedUnitFrenetCurve) {α b x y l r : ℝ}
    (h : Motion C α b x y)
    (zero : (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=0)
    (cap : C.period*(∫ s in (0:ℝ)..C.period,C.positionCurvature s^2) ≤ 36*π)
    (sign : TwoArcs C.positionCurvature C.period l r) :
    b=0 ∧ r=l+C.period/2 ∧ Hit C x y l ∧ Hit C x y r ∧
    (∫ s in l..r,C.positionCurvature s)=3*π/2 ∧
    (∫ s in (0:ℝ)..C.period,|C.positionCurvature s|)=3*π ∧ 0 < α ∧ Once C α x y := by
  obtain ⟨e,m,i,j⟩ := h.marked zero cap sign
  refine ⟨e,m,i,j,h.signed_turn zero cap sign,?_⟩
  apply centered_once C _ i.1 i.2.1 i.2.2 cap
  intro s
  rw [h,e,zero_mul,sub_zero]

/-- Coefficients in the original coordinates, allowing translation. -/
def Similarity (C : ClosedUnitFrenetCurve) (α b u v : ℝ) : Prop :=
  ∀ s,C.positionForce s = -α*C.normalSupport s-b*C.tangentSupport s+u*C.ty s-v*C.tx s

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Similarity
variable {C : ClosedUnitFrenetCurve} {α b u v : ℝ} (h : Similarity C α b u v)
include h

theorem nonzero : 0 < α^2+b^2 := by
  by_contra! g
  have i : α=0 := by nlinarith [sq_nonneg b]
  have j : b=0 := by nlinarith [sq_nonneg α]
  apply C.no_closed_translator_position_force u v
  intro s
  rw [h,i,j]
  ring

theorem center :
    ∃ x y : ℝ,Motion C α b x y ∧ u= -α*x+b*y ∧ v= -α*y-b*x := by
  let x := (-α*u-b*v)/(α^2+b^2)
  let y := (b*u-α*v)/(α^2+b^2)
  have e := h.nonzero.ne'
  have i : u= -α*x+b*y := by unfold x y;field_simp;ring
  have j : v= -α*y-b*x := by unfold x y;field_simp;ring
  refine ⟨x,y,?_,i,j⟩
  intro s
  rw [h,i,j]
  unfold ClosedUnitFrenetCurve.normalSupport ClosedUnitFrenetCurve.tangentSupport
  ring

theorem positive : 0 < α := by
  obtain ⟨x,y,g,_⟩ := h.center
  exact g.orbit.dilation_pos C.period_pos

end Similarity

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

namespace Similarity
variable {C : ClosedUnitFrenetCurve} {α b u v l r : ℝ} (h : Similarity C α b u v)
variable (zero : (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=0)
    (cap : C.period*(∫ s in (0:ℝ)..C.period,C.positionCurvature s^2) ≤ 36*π)
    (sign : TwoArcs C.positionCurvature C.period l r)
include h zero cap sign

theorem initial_center :
    Motion C α b (-u/α) (-v/α) ∧ b=0 := by
  obtain ⟨x,y,g,i,j⟩ := h.center
  have e := (g.marked zero cap sign).1
  rw [e,zero_mul,add_zero] at i
  rw [e,zero_mul,sub_zero] at j
  have p := h.positive
  have s : -u/α=x := by rw [div_eq_iff p.ne'];linarith
  have t : -v/α=y := by rw [div_eq_iff p.ne'];linarith
  rw [s,t]
  exact ⟨g,e⟩

theorem signs :
    (∀ s ∈ Ioo l r,0 < C.positionCurvature s) ∧
    (∀ s ∈ Ioo r (l+C.period),C.positionCurvature s < 0) :=
  (h.initial_center zero cap sign).1.strict zero cap sign

end Similarity

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

/-- Rigidity with arbitrary translational and angular coefficients.
The endpoint locations, rotation, half-period and exact physical
parametrization all follow from the two weak sign intervals. -/
theorem paired (C : ClosedUnitFrenetCurve) {α b u v l r : ℝ}
    (shape : ∀ s,C.positionForce s =
      -α*C.normalSupport s-b*C.tangentSupport s+u*C.ty s-v*C.tx s)
    (zero : (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=0)
    (cap : C.period*(∫ s in (0:ℝ)..C.period,C.positionCurvature s^2) ≤ 36*π)
    (sign : TwoArcs C.positionCurvature C.period l r) :
    b=0 ∧ r=l+C.period/2 ∧ Hit C (-u/α) (-v/α) l ∧ Hit C (-u/α) (-v/α) r ∧
    (∫ s in l..r,C.positionCurvature s)=3*π/2 ∧
    (∫ s in (0:ℝ)..C.period,|C.positionCurvature s|)=3*π ∧
    0 < α ∧ Once C α (-u/α) (-v/α) :=
  paired_centered C ((show Similarity C α b u v from shape).initial_center zero cap sign).1
    zero cap sign

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

/-- An energy gap for non-Bernoulli profiles with one interval of
each weak curvature sign and zero turning number. -/
theorem paired_gap (C : ClosedUnitFrenetCurve) {α b u v l r : ℝ}
    (shape : Similarity C α b u v)
    (zero : (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=0)
    (sign : TwoArcs C.positionCurvature C.period l r)
    (other : b ≠ 0 ∨ ¬Once C α (-u/α) (-v/α)) :
    36*π < C.period*(∫ s in (0:ℝ)..C.period,C.positionCurvature s^2) := by
  by_contra! cap
  obtain ⟨e,_,_,_,_,_,_,w⟩ := paired C shape zero cap sign
  exact other.elim (fun i => i e) (fun j => j w)

/-- At low energy an exception must turn backwards somewhere even
when the period is split at the minimum and maximum tangent angle. -/
theorem reverse_turn (C : ClosedUnitFrenetCurve) {α b u v : ℝ}
    (shape : Similarity C α b u v)
    (zero : (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=0)
    (cap : C.period*(∫ s in (0:ℝ)..C.period,C.positionCurvature s^2) ≤ 36*π)
    (other : b ≠ 0 ∨ ¬Once C α (-u/α) (-v/α))
    {l r : ℝ} (lr : l < r) (rl : r < l+C.period) :
    (∃ s ∈ Ioo l r,C.positionCurvature s < 0) ∨
      ∃ s ∈ Ioo r (l+C.period),0 < C.positionCurvature s := by
  by_contra! bad
  exact (paired_gap C shape zero ⟨lr,rl,bad.1,bad.2⟩ other).not_ge cap

end ClosedSimilarity.Paired

#print axioms ClosedSimilarity.Paired.paired_centered
#print axioms ClosedSimilarity.Paired.Similarity.nonzero
#print axioms ClosedSimilarity.Paired.Similarity.center
#print axioms ClosedSimilarity.Paired.Similarity.positive
#print axioms ClosedSimilarity.Paired.Similarity.initial_center
#print axioms ClosedSimilarity.Paired.Similarity.signs
#print axioms ClosedSimilarity.Paired.paired
#print axioms ClosedSimilarity.Paired.paired_gap
#print axioms ClosedSimilarity.Paired.reverse_turn
