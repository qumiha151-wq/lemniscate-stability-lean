import OneTurnFlow.SmoothRound

/-! # An explicit shift to a single fixed round parametrization -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning ClosedSimilarity.Turning.Physical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace OneTurnFlow


def reference (S x : ℝ) := (-S⁻¹) • (Complex.I*rot S x)
def phase (p : ClosedFrenetCurve) (S : ℝ) := -(p.tangent 0).arg/S

theorem circle_phase (p : ClosedFrenetCurve) {S : ℝ} (sn : S≠0) :
    (fun x => circle p S (x+phase p S))=reference S := by
  funext x
  have z := Complex.norm_mul_exp_arg_mul_I (p.tangent 0)
  rw [p.tangent_unit,Complex.ofReal_one,one_mul] at z
  have e : S*(x+phase p S)=S*x-(p.tangent 0).arg := by
    rw [phase,mul_add,mul_div_cancel₀ _ sn,sub_eq_add_neg]
  have h : p.tangent 0*rot S (x+phase p S)=rot S x := by
    rw [rot,e,Complex.ofReal_sub,sub_mul]
    nth_rw 1 [←z]
    rw [←Complex.exp_add,add_sub_cancel,rot]
  rw [circle,circleT,h,reference]

theorem whole_turn (p : ClosedFrenetCurve) :
    Complex.exp ((↑(∫ x in (0:ℝ)..p.period,p.curvature x):ℂ)*Complex.I)=1 := by
  obtain ⟨m,a⟩ := Minimum.total_turn (asPlane p)
  rw [curvature_match] at a
  change (∫ x in (0:ℝ)..p.period,p.curvature x)=m*tau at a
  rw [a,tau]
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I m using 2
  ring

theorem unit_periodic (p : ClosedFrenetCurve) : Function.Periodic (unitCurve p) 1 := by
  intro x
  rw [unitCurve,unitCurve,mul_add,mul_one,p.curve_periodic]

theorem circle_periodic (p : ClosedFrenetCurve) {S : ℝ}
    (h : (∫ x in (0:ℝ)..p.period,p.curvature x)=S) : Function.Periodic (circle p S) 1 := by
  have a := whole_turn p
  rw [h] at a
  intro x
  simp only [circle,circleT,rot,mul_add,mul_one,Complex.ofReal_add,add_mul,
    Complex.exp_add,a]

theorem periodic_all {f : ℝ → ℂ} (a : Function.Periodic f 1) (i : ℕ) :
    Function.Periodic (iteratedDeriv i f) 1 := by
  have e := iteratedDeriv_comp_add_const i f 1
  rw [show (fun x => f (x+1))=f from funext a] at e
  exact fun x => congrFun e.symm x

variable (c : ForwardImmersion)

def aligned (t x : ℝ) :=
  unitCurve (profile c t) (x+phase (profile c t) (turn c))

/-- A single reference, distinguished by tangent 1 at x=0, and
uniform convergence on the full real line, at each derivative order. -/
def FixedCircleLimit : Prop :=
  ∀ i : ℕ,TendstoUniformly (fun t => iteratedDeriv i (aligned c t))
    (iteratedDeriv i (reference (turn c))) atTop

theorem fixed_circle (hf : c.IsNormalFEF) (sn : turn c≠0) (lim : SmoothRoundLimit c) :
    FixedCircleLimit c := by
  intro i
  apply Metric.tendstoUniformly_iff.mpr
  intro ε ep
  filter_upwards [eventually_ge_atTop 0,Metric.tendstoUniformlyOn_iff.mp (lim i) ε ep]
    with t ht w
  intro x
  let p := profile c t
  have y := (periodic_all (unit_periodic p) i).sub
    (periodic_all (circle_periodic p (profile_turn c hf ht)) i)
  obtain ⟨z,hz,a⟩ := y.exists_mem_Ico one_pos (x+phase p (turn c)) 0
  rw [zero_add] at hz
  have b := w z ⟨hz.1,hz.2.le⟩
  rw [dist_zero_left] at b
  unfold aligned
  rw [dist_comm,dist_eq_norm,←circle_phase p sn,iteratedDeriv_comp_add_const,
    iteratedDeriv_comp_add_const]
  rw [Pi.sub_apply,Pi.sub_apply] at a
  rw [a]
  exact b

end OneTurnFlow

#print axioms OneTurnFlow.fixed_circle
