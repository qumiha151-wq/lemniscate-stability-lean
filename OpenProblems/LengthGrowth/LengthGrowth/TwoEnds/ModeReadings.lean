import LengthGrowth.TwoEnds.NeumannForcing

/-! # Identification of the two oriented integrals with a single Neumann coefficient -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}


open Gauge
namespace System
variable (D : System a n R l m η C B)

open Grid

open Neumann

def data (x : Sources) : Neumann.Data := ⟨(D.frame x).width,D.V x,D.P x,D.drift x⟩

theorem Evolution.regular (e : D.Evolution x) : (D.data x).Regular :=
  ⟨(e.good D).size.c,(e.good D).positive,e.contV D,e.contP D,e.contB D⟩

theorem Evolution.mode_eq (e : D.Evolution x) (ξ : ℝ) (ht : 0 ≤ t) :
    D.cosine x ξ t = (D.data x).mode ξ t := by
  have c : Continuous (fun z => D.V x t z * cos (ξ*z)) :=
    ((e.contV D).uncurry_left t).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id'))
  unfold cosine
  rw [Pi.add_apply,Wing.moment,Wing.moment,Weak.avg,Weak.avg]
  apply e.integral D t c
  intro s hs
  obtain ⟨h,k⟩ := e.readV D ht s hs.1
  simp only [h,k,Pi.neg_apply,Panel.weight,Panel.wave]
  constructor <;> ring

theorem reverse_low (ξ v p g m z r c b : ℝ) :
    Green.low ξ (-v) p (-g-(m-z*r)) c b =
      -Green.low (-ξ) v p (g-(-1)*(m-z*r)) c b := by
  rw [Green.low,Green.low]
  ring

theorem Evolution.rate_eq (e : D.Evolution x) (ξ : ℝ) (ht : 0 ≤ t) :
    D.lowRate x ξ t = (D.data x).rate ξ t := by
  unfold lowRate
  rw [Pi.add_apply,Wing.reducedRate,Wing.reducedRate,Weak.avg,Weak.avg]
  apply e.integral D t ((e.regular D).integrand _ ξ t)
  intro s hs
  obtain ⟨a₁,b₁⟩ := e.readV D ht s hs.1
  obtain ⟨a₂,b₂⟩ := e.readP D ht s hs.1
  obtain ⟨a₃,b₃⟩ := e.readG D ht s hs.1
  have p : (D.right.P.panel x).sign = 1 := rfl
  have q : (D.left.P.panel x).sign = -1 := rfl
  have u (r : ℝ) : ξ * (1/r) = ξ/r := by ring
  have v (r : ℝ) : ξ * (-1/r) = -(ξ/r) := by ring
  simp only [Neumann.Data.integrand,data,drift,a₁,a₂,a₃,b₁,b₂,b₃,Pi.neg_apply,Wing.decay,
    Green.reduced,Green.drift,Panel.wave,Panel.pulse,Panel.freq,Panel.factor,p,q,u,v]
  constructor
  · rw [one_mul,mul_comm]
  rw [reverse_low,neg_mul,mul_comm]

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.rate_eq
