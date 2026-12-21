import LengthGrowth.TwoEnds.PairedCorrections

/-! # Weighted speed equations in both outward coordinates -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 220000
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

def velocityPair (x : Sources) (t : ℝ) : Targets :=
  (D.right.P.predicted x t,D.left.P.predicted x t)

theorem predicted_cont (hx : ‖x‖ ≤ radius R) :
    Continuous (D.velocityPair x) := by
  have e (S : Strip a η C) (p : S.In x) : Continuous (S.P.predicted x) := by
    have f := (Gauge.predicted D.front D.weight D.cost).cont S x p
    change Continuous (fun z : ℝ × ℝ => S.P.predicted x z.1) at f
    have g := f.comp (continuous_id' (X := ℝ) |>.prodMk (continuous_const (y := (0:ℝ))))
    exact g
  exact (e D.right hx).prodMk (e D.left hx)

theorem rates_trace (hx : ‖x‖ ≤ radius R) :
    ∀ᵐ t ∂half, traceSpeed (D.rates x) t =
      (weightedRate a l η t + D.right.P.correction x t,
        weightedRate a m η t + D.left.P.correction x t) := by
  filter_upwards [Lp.coeFn_add D.Z.P.b (D.right.P.liftRate x),
    Lp.coeFn_add D.Z.Q.b (D.left.P.liftRate x),D.Z.P.rate,D.Z.Q.rate,
    D.right.lift hx,D.left.lift hx] with t p q j k e f
  simp only [traceSpeed,rates,p,q,Pi.add_apply,j,k,e,f]

theorem velocity_ae (hx : ‖x‖ ≤ radius R) (e : D.rates x = x.2) :
    ∀ᵐ t ∂half, fade η t • traceSpeed (D.U.S x).2 t = D.velocityPair x t := by
  filter_upwards [D.rates_trace hx,D.U.lengths x,half_pos] with t p q ht
  rw [q,← e,p,smul_add,physical_rates D.front D.lengths.1 D.lengths.2 ht.le,velocityPair,
    D.right.P.predicted_split D.front D.lengths.1 x ht.le,
    D.left.P.predicted_split D.front D.lengths.2 x ht.le]
  have r : D.right.P.sign = 1 := rfl
  have u : D.left.P.sign = -1 := rfl
  rw [r,u,one_mul,neg_one_mul]
  rfl

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.predicted_cont
#print axioms LengthGrowth.TwoEnds.Motion.System.velocity_ae
