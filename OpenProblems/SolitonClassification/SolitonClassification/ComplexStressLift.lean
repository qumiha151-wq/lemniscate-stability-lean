import SolitonClassification.ComplexStressQuadratic
import Mathlib.Tactic.FinCases

noncomputable section
namespace ClosedSimilarity.ComplexStress

private def term (p atPair : Fin 6 × Fin 6) (value : ℂ) : ℂ :=
  if p = atPair then value else 0

/-- Adjoin the coordinates k² and 1 so that the cubic stress system becomes homogeneous quadratic. -/
def stressTensor (a b : ℂ) : Tensor 6 := fun p =>
  ![term p (1,5) 1,
    term p (2,5) 1 - term p (0,4) (1/2),
    term p (0,3) 1 - term p (5,5) b,
    term p (5,5) a - term p (0,2) 1,
    term p (0,1) 2, 0]

def liftState (u : State) : QState 6 := ![u 0,u 1,u 2,u 3,(u 0)^2,1]

def projectState (y : QState 6) : State := ![y 0,y 1,y 2,y 3]

theorem stress_tensor_apply (a b : ℂ) (y : QState 6) (i : Fin 6) :
    bil (stressTensor a b) y y i = ![y 1*y 5, y 2*y 5-(1/2)*y 0*y 4,
        y 0*y 3-b*y 5*y 5, a*y 5*y 5-y 0*y 2, 2*y 0*y 1, 0] i := by
  fin_cases i <;> simp [bil,stressTensor,term,sub_mul,Finset.sum_sub_distrib,ite_mul]

theorem init_bound (u : State) {B : ℝ} (hb : 0≤B) (hu : ‖u‖≤B) (i : Fin 6) :
    ‖liftState u i‖≤(1+B)^2 := by
  have h (j : Fin 4) := (norm_le_pi_norm u j).trans hu
  have sq : ‖u 0‖^2 ≤ B^2 := pow_le_pow_left₀ (norm_nonneg _) (h 0) _
  have hb1 : B≤(1+B)^2 := by nlinarith [sq_nonneg B]
  have ab : |1+B|=1+B := abs_of_nonneg (by linarith)
  fin_cases i <;> simp [liftState,norm_pow,ab] <;> first | exact (h _).trans hb1 | nlinarith [sq_nonneg B]

@[simp] theorem project_lift (u : State) : projectState (liftState u)=u := by
  funext i
  fin_cases i <;> rfl

end ClosedSimilarity.ComplexStress

