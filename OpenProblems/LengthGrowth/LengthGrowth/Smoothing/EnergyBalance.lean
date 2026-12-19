import LengthGrowth.Smoothing.UnitRates

/-! # Moving the one high derivative off the nonlinear remainder -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace LengthGrowth.Smoothing


variable (g : PeriodicRegularPosition) (i : ℕ)

theorem linear_identity :
    (∫ x in (0:ℝ)..1,K g (i+1) x*K g (i+5) x)=A g (i+3) := by
  rw [periodic_ibp (K_d g (i+1)) (K_d g (i+4)) (K_c g _) (K_c g _) (K_ends g _) (K_ends g _),
    periodic_ibp (K_d g (i+2)) (K_d g (i+3)) (K_c g _) (K_c g _) (K_ends g _) (K_ends g _),neg_neg]
  simp only [A,sq]

def workTerm := ∫ x in (0:ℝ)..1,K g (i+2) x*N g i x
def metricTerm := ∫ x in (0:ℝ)..1,W g x*K g (i+1) x^2
def dilationTerm := (2*(i+1:ℝ)+1)*(∫ x in (0:ℝ)..1,W g x)*A g (i+1)

def balance := -2*A g (i+3)-2*workTerm g i-metricTerm g i+dilationTerm g i

theorem scaled_mass :
    g.length^(2*(i+1)+1+4)*massRate g (i+1)=
      -2*workTerm g i-2*A g (i+3)-metricTerm g i := by
  have p := (K_c g (i+1)).mul (N'_c g i)
  have q := (K_c g (i+1)).mul (K_c g (i+5))
  have r := (W_c g).mul ((K_c g (i+1)).pow 2)
  have a := pull_int g (2*(i+1)+1+4) (rate_c g (i+1))
  simp_rw [rate_step] at a
  have z := periodic_ibp (K_d g (i+1)) (N_d g i)
    (K_c g (i+2)) (N'_c g i) (K_ends g _) (N_ends g i)
  rw [intervalIntegral.integral_sub (f:=fun x =>
      2*(K g (i+1) x*N' g i x)-2*(K g (i+1) x*K g (i+5) x))
      (g:=fun x => W g x*K g (i+1) x^2)
      (((p.const_mul _).sub (q.const_mul _)).intervalIntegrable ..) (r.intervalIntegrable ..),
    intervalIntegral.integral_sub (f:=fun x => 2*(K g (i+1) x*N' g i x))
      (g:=fun x => 2*(K g (i+1) x*K g (i+5) x))
      ((p.const_mul _).intervalIntegrable ..) ((q.const_mul _).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    z,linear_identity,mul_neg,←neg_mul] at a
  exact a.symm

theorem balance_eq :
    balance g i=g.length^4*(
      (↑(2*(i+1)+1:ℕ)*g.length^(2*(i+1))*materialLengthRate g.position g.period)*
      mass g.position g.period (i+1)+g.length^(2*(i+1)+1)*massRate g (i+1)) := by
  rw [balance,dilationTerm,W_integral,A_eq g (i+1),mass,mul_add (g.length^4),
    ←mul_assoc (g.length^4) (g.length^(2*(i+1)+1)),←pow_add,
    Nat.add_comm 4,scaled_mass]
  rw [pow_succ g.length (2*(i+1))]
  push_cast
  ring

end LengthGrowth.Smoothing

#print axioms LengthGrowth.Smoothing.balance_eq
