import LengthGrowth.TwoEnds.OffsetDerivative

/-! # The length ODE on both moving arms, including at the initial time -/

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

def span (x : Sources) (t : ℝ) : Targets := (D.right.len t,D.left.len t) + D.U.offsets x t

def endFlux (x : Sources) (t : ℝ) : Targets :=
  (-D.right.P.full x t (D.right.len t),-D.left.P.full x t (D.left.len t))

theorem span_zero (x : Sources) : D.span x 0 = (l,m) := by
  rw [span,(D.U.positions D.weight x).1,add_zero]
  change (lengthAt l a.w 0,lengthAt m a.w 0) = _
  simp [lengthAt]

theorem span_pos (hx : ‖x‖ ≤ radius R) (t : ℝ) :
    0 < (D.span x t).1 ∧ 0 < (D.span x t).2 := by
  have e (S : Strip a η C) (j : S.In x) : 0 < S.len t + S.P.move x t := by
    have p := S.length t
    have f := Chart.mono p (S.move j t) (zero_lt_one.trans_le p)
    rw [(Chart.origin (r := 0) (w := 0) p _ (s := 0) (by linarith)).1,
      (Chart.last (r := 0) (w := 0) p _ (s := S.len t) (by linarith)).1] at f
    exact f
  exact ⟨e D.right hx,e D.left hx⟩

theorem endFlux_eq (hx : ‖x‖ ≤ radius R) (ht : 0 ≤ t) :
    D.endFlux x t = (a.w,a.w) + D.velocityPair x t := by
  rw [velocityPair,D.right.P.predicted_eq D.front D.lengths.1 x ht (D.right.move hx t),
    D.left.P.predicted_eq D.front D.lengths.2 x ht (D.left.move hx t)]
  simp only [Prod.mk_add_mk,add_sub_cancel,endFlux]
  exact Prod.ext (by dsimp [endFlux]; abel) (by dsimp [endFlux]; abel)

theorem len_within (l w : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (lengthAt l w) w (Ici 0) t := by
  have u := (((hasDerivAt_id' t).const_mul w).const_add l).hasDerivWithinAt (s := Ici 0)
  rw [mul_one] at u
  exact u.congr (fun _ e => by rw [lengthAt,max_eq_left (mem_Ici.mp e)])
    (by rw [lengthAt,max_eq_left ht])

theorem span_law (hx : ‖x‖ ≤ radius R) (e : D.rates x = x.2) (ht : 0 ≤ t) :
    HasDerivWithinAt (D.span x) (D.endFlux x t) (Ici 0) t := by
  rw [D.endFlux_eq hx ht]
  exact ((len_within l a.w ht).prodMk (len_within m a.w ht)).add (D.offsets_within hx e ht)

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.span_pos
#print axioms LengthGrowth.TwoEnds.Motion.System.span_law
