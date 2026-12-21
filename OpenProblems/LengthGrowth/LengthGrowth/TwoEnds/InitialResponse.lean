import LengthGrowth.TwoEnds.JointTraces

/-! # A square-root estimate for the signed readings of the forced solution -/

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

variable {P : Loads → PairFields → Prop}

variable {S : Loads →L[ℝ] PairFields}
variable (p : Side a l D) (q : Side a m D)

def responseCost (D C : ℝ) := 3 * (1+D) * C

def initialResponse (T : Traces S C) (n : ℤ) :=
  (beta n p.diff q.diff).comp T.initial

theorem comparison (e : m ≤ 4*l) : sqrt l + sqrt m ≤ 3 * sqrt l := by
  have j := Real.sqrt_le_sqrt e
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show sqrt 4 = 2 from by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]] at j
  linarith only [j]

theorem response_bound (T : Traces S C) (n : ℤ) (c : 0 ≤ C) (d : 0 ≤ D)
    (e : m ≤ 4*l) :
    ‖initialResponse p q T n‖ ≤ responseCost D C * sqrt l := by
  refine ((beta n p.diff q.diff).opNorm_comp_le T.initial).trans ?_
  refine (mul_le_mul (beta_norm n p.diff q.diff d) (T.initial_bound c)
    (norm_nonneg _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (comparison e) (by positivity : 0 ≤ 1+D)) c).trans_eq ?_
  unfold responseCost
  ring

structure Coupling (l A B : ℝ) (I : Loads →L[ℝ] Targets) (F : Targets →L[ℝ] Loads) where
  U : JointInput →L[ℝ] JointInput
  bound : Controlled U l A B
  load : ∀ g h, (U (g,h)).1 + F (U (g,h)).2 = g
  data : ∀ g h, I (U (g,h)).1 + (U (g,h)).2 = h

theorem couple (T : Traces S C) (n : ℤ) (c : 0 ≤ C) (d : 0 ≤ D) (hl : 1 ≤ l)
    (e : m ≤ 4*l) (F : Targets →L[ℝ] Loads) (y : ‖F‖ ≤ A/(l*sqrt l))
    (b : 2*A*responseCost D C ≤ l) :
    Nonempty (Coupling l A (responseCost D C) (initialResponse p q T n) F) := by
  obtain ⟨U,u,k⟩ := controlled_block hl b _ F (response_bound p q T n c d e) y
  exact ⟨U,u,fun g h => (k g h).1,fun g h => (k g h).2⟩

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.response_bound
#print axioms LengthGrowth.TwoEnds.Closing.couple
