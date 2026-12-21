import LengthGrowth.TwoEnds.RemoveTimeWeight

/-! # The whole-line right inverse with a free central initial trace -/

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

/-- The input and both outputs carry the positive exponential weight.
The last two fields also give the unweighted dynamics. -/
structure LineInverse (M : ArmModel a) (η : ℝ) where
  P : WholeLoad →L[ℝ] Time LineJet
  Q : WholeLoad →L[ℝ] Time Whole
  U : ℝ → WholeLoad →L[ℝ] LineLow
  estimate : ∃ C : ℝ, 0 < C ∧ ∀ g t, ‖P g‖ + ‖Q g‖ + ‖U t g‖ ≤ C * ‖g‖
  continuous : ∀ g, Continuous (fun t => U t g)
  trace : ∀ g, ∀ᵐ t ∂volume, ∀ i, U t g i = P g t (lowIndex i)
  h2 : ∀ g t, WholeH2 (U t g)
  spatial : ∀ g, ∀ᵐ t ∂volume, WholeH4 (fun i => ⇑(P g t i)) ∧ ∀ i, RealLine (P g t i)
  primitive : ∀ g s t, U t g 0 - U s g 0 = ∫ r in s..t, Q g r + η • P g r 0
  rhs : ∀ g : WholeLoad, (∀ᵐ t ∂half, RealLine (g t)) →
    ∀ᵐ t ∂half, Q g t = g t + M.eval (P g t) ∧ RealLine (Q g t)
  physical : ∀ g, WholeWeak (fun t => unshift η (P g) t 0) (unshift η (Q g))
  equation : ∀ g : WholeLoad, (∀ᵐ t ∂half, RealLine (g t)) →
    ∀ᵐ t ∂half, unshift η (Q g) t = Real.exp (-η*t) • g t + M.eval (unshift η (P g) t)

def lineInverse (M : ArmModel a) (h : CenterPair a J K)
    (c : Chart (farL a.w + J) η) (b : Chart (farEven a.w + K) η) : LineInverse M η where
  P := spaceMap c b
  Q := rateMap c b
  U := traceMap c b
  estimate := whole_bound c b
  continuous := traceMap_continuous c b
  trace := traceMap_ae c b
  h2 := center_h2 c b
  spatial := center_spatial c b
  primitive := center_primitive c b
  rhs _ := center_rhs c b M h
  physical := center_physical c b
  equation _ := physical_rhs c b M h

theorem CenterPair.charts (h : CenterPair a J K) {ε : ℝ} (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧
      Nonempty (Chart (farL a.w + J) η) ∧ Nonempty (Chart (farEven a.w + K) η) ∧
      ∃ r : Chart evenA η, ∀ t, t ≤ 0 → r.U t = 0 := by
  obtain ⟨η,i,j,k,l,m,n⟩ := h.solvers e
  obtain ⟨r⟩ := n.chart green_right
  exact ⟨η,i,j,k,l.chart green_left,m.chart green_right,r,r.initial (by linarith)⟩

theorem line_and_ends (h : Matching.Front a) (M : ArmModel a) {ε : ℝ} (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧ Nonempty (LineInverse M η) ∧
      ∃ r : Chart evenA η, ∀ t, t ≤ 0 → r.U t = 0 := by
  obtain ⟨J,K,p⟩ := center_pair h
  obtain ⟨η,i,j,k,⟨c⟩,⟨b⟩,r,t⟩ := p.charts e
  exact ⟨η,i,j,k,⟨lineInverse M p c b⟩,r,t⟩

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.lineInverse
#print axioms LengthGrowth.TwoEnds.CenterPair.charts
#print axioms LengthGrowth.TwoEnds.line_and_ends
