import BernoulliFlow.EntryCoercivity

/-! # Four-mode trial curvature and dual correction -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


open ClosedSimilarity ClosedSimilarity.Paired ClosedSimilarity.Turning
namespace Entry

def barK (t : ℝ) :=
  2.39122*si 1 t+(-0.10779)*si 3 t+0.00466*si 5 t+(-0.00020)*si 7 t
def barD (t : ℝ) :=
  2.39122*co 1 t+(-0.32337)*co 3 t+0.0233*co 5 t+(-0.0014)*co 7 t
def barA (t : ℝ) :=
  (-2.39122)*si 1 t+0.97011*si 3 t+(-0.1165)*si 5 t+0.0098*si 7 t

def Y (t : ℝ) :=
  0.0581*co 1 t+0.0617*co 3 t+(-0.0107)*co 5 t+0.0009*co 7 t
def V (t : ℝ) :=
  (-0.0581)*si 1 t+(-0.1851)*si 3 t+0.0535*si 5 t+(-0.0063)*si 7 t
def U (t : ℝ) :=
  (-0.0581)*co 1 t+(-0.5553)*co 3 t+0.2675*co 5 t+(-0.0441)*co 7 t

def rhs (t : ℝ) := 0.53*barD t-0.50*Turning.slope t
def err (t : ℝ) := rhs t+0.47*U t+pot t*Y t

@[fun_prop] theorem barK_c : Continuous barK := by unfold barK;fun_prop
@[fun_prop] theorem barD_c : Continuous barD := by unfold barD;fun_prop
@[fun_prop] theorem barA_c : Continuous barA := by unfold barA;fun_prop
@[fun_prop] theorem Y_c : Continuous Y := by unfold Y;fun_prop
@[fun_prop] theorem V_c : Continuous V := by unfold V;fun_prop
@[fun_prop] theorem U_c : Continuous U := by unfold U;fun_prop
@[fun_prop] theorem rhs_c : Continuous rhs := by unfold rhs;fun_prop
@[fun_prop] theorem err_c : Continuous err := by unfold err;fun_prop

theorem barK_p : Function.Periodic barK tau := by
  intro t;unfold barK;simp only [si_p _ t]

theorem barK_d (t : ℝ) : HasDerivAt barK (barD t) t := by
  apply (((((si_d 1 t).const_mul 2.39122).add
    ((si_d 3 t).const_mul (-0.10779))).add
    ((si_d 5 t).const_mul 0.00466)).add
    ((si_d 7 t).const_mul (-0.00020))).congr_deriv
  unfold barD;push_cast;ring

theorem barD_d (t : ℝ) : HasDerivAt barD (barA t) t := by
  apply (((((co_d 1 t).const_mul 2.39122).add
    ((co_d 3 t).const_mul (-0.32337))).add
    ((co_d 5 t).const_mul 0.0233)).add
    ((co_d 7 t).const_mul (-0.0014))).congr_deriv
  unfold barA;push_cast;ring

theorem Y_d (t : ℝ) : HasDerivAt Y (V t) t := by
  apply (((((co_d 1 t).const_mul 0.0581).add
    ((co_d 3 t).const_mul 0.0617)).add
    ((co_d 5 t).const_mul (-0.0107))).add
    ((co_d 7 t).const_mul 0.0009)).congr_deriv
  unfold V;push_cast;ring

theorem V_d (t : ℝ) : HasDerivAt V (U t) t := by
  apply (((((si_d 1 t).const_mul (-0.0581)).add
    ((si_d 3 t).const_mul (-0.1851))).add
    ((si_d 5 t).const_mul 0.0535)).add
    ((si_d 7 t).const_mul (-0.0063))).congr_deriv
  unfold U;push_cast;ring

theorem Y_axial : Axial Y V := by
  refine ⟨?_,Y_d,V_c,?_,?_⟩
  · intro t;unfold Y;simp only [co_p _ t]
  · unfold Y;av_ring;norm_num
  · unfold Y;av_ring;norm_num

end Entry

end BernoulliFlow

#print axioms BernoulliFlow.Entry.barK_d
#print axioms BernoulliFlow.Entry.barD_d
#print axioms BernoulliFlow.Entry.Y_axial
#print axioms BernoulliFlow.Entry.V_d
