import LengthGrowth.ActualFlow.BellColumns
import LengthGrowth.ActualFlow.BellJet
import LengthGrowth.ActualFlow.BellBudgetPoint
import LengthGrowth.ActualFlow.ReadCore
import LengthGrowth.ActualFlow.ScalePrimitivePull

/-! The representative is identified on the open interval. The
Volterra terms only use the zeroth and first derivatives. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

private theorem bell_expand {K U w v z : ℝ → ℝ} {m x : ℝ}
    (h₀ : ∀ y, U (m*y) = w y) (h₁ : ∀ y, deriv U (m*y) = v y)
    (h₂ : deriv (deriv U) (m*x) = z x) :
    bNonlin K U (m*x) = BellVars.full
      ⟨fun _ => m, fun y => K (m*y), fun y => deriv K (m*y),
       fun y => deriv (deriv K) (m*y),w,v,z⟩ x := by
  unfold bNonlin Quarter.variation gNonlin
  rw [scaled_integral m x,scaled_integral m x,h₂]
  simp only [h₀,h₁,BellVars.full,BellVars.poly,BellVars.vary,BellVars.quadratic]

theorem bell_norm_congr {L : ℝ} {f g : ℝ → ℝ} (h : EqOn f g (Ioo 0 L)) :
    endNorm L f = endNorm L g := by
  unfold endNorm
  rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo (fun x hx => congrArg (· ^ 2) (h hx))

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}
variable {D J F T : ℝ}

namespace ReadFamily

variable (S : ReadFamily a R D η K M N J ρ F T) {g : Forcing}

theorem rest_open (ha : Matching.Front a) (hg : readBall a R D η K M N J ρ g) :
    ∀ᵐ t ∂half, EqOn (S.rest g t)
      (S.tailPart g t + (S.bvar g t).full) (Ioo 0 (lengthAt R a.w t)) := by
  filter_upwards [S.pen_jet ha hg] with t hj
  intro x hx
  have he : bNonlin a.k (excess a (lengthAt R a.w t) (S.offset g t) (S.u g t))
      (stretch (lengthAt R a.w t) (S.offset g t)*x) = (S.bvar g t).full x :=
    bell_expand (w := S.pen g t 0) (v := S.pen g t 1) (z := S.pen g t 2)
      (fun y => (S.pen_first hg t y).1) (fun y => (S.pen_first hg t y).2) (hj x hx).2.2
  simp only [rest,Pi.add_apply,tailPart,ratePart,rateTail,he]
  ring

end ReadFamily

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.rest_open
