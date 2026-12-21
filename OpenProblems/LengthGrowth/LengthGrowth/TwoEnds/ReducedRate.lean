import LengthGrowth.TwoEnds.FluxRepresentation

/-! # Joint continuity after eliminating all second and higher curvature derivatives -/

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

open Grid Arc
namespace Green
variable {P : Panel} {F : Frame} {ξ ε h p q r y c b z j κ : ℝ}

variable {H U Q R W G D : ℝ → ℝ}

theorem continuous {H U G : ℝ → ℝ → ℝ}
    (a : P.Good) (k : F.Good) (ξ : ℝ)
    (h : Continuous (Function.uncurry H)) (u : Continuous (Function.uncurry U))
    (g : Continuous (Function.uncurry G)) :
    Continuous (fun y : ℝ × ℝ => reduced P F ξ y.1 y.2
      (H y.1 y.2) (U y.1 y.2) (G y.1 y.2)) := by
  obtain ⟨z,v,_,_⟩ := a.space_cont P F k
  have f : Continuous (fun y : ℝ × ℝ => P.freq F ξ y.1) :=
    continuous_const.mul (continuous_const.div (k.size.c.comp continuous_fst)
      (fun y => (k.positive y.1).ne'))
  have l := k.shift.r.comp (continuous_fst (Y := ℝ))
  have j := k.size.r.comp (continuous_fst (Y := ℝ))
  have d : Continuous (fun y : ℝ × ℝ => drift P F y.1 y.2 (G y.1 y.2)) :=
    g.sub (continuous_const.mul (l.sub (z.mul j)))
  have q := (continuous_const (y := ξ)).mul z
  exact v.mul ((((((((f.pow 4).neg.mul h).add
    ((continuous_const.mul h).mul (u.pow 2))).sub
      (continuous_const.mul (h.pow 5))).add (continuous_const.mul h)).add
        (d.mul u)).mul (Real.continuous_cos.comp q)).sub
          ((((continuous_const.mul f).mul (h.pow 2)).mul u).mul (Real.continuous_sin.comp q)))

end Green
namespace Wing
variable (P : Wing l a.w η C)

def decay (x : Sources) (F : Frame) (ξ t s : ℝ) :=
  Green.reduced (P.panel x) F ξ t s (P.unitValue x t s) (P.unitSlope x t s) (P.unitFlux x t s)

def reducedRate (x : Sources) (F : Frame) (ξ : ℝ) := Weak.avg (P.decay x F ξ)

end Wing

namespace Gauge.Strip
variable (S : Strip a η C) {F : Frame}

theorem decay_cont (hx : S.In x) (e : S.P.FollowsLength x) (k : F.Good) (ξ : ℝ) :
    Continuous (Function.uncurry (S.P.decay x F ξ)) :=
  Green.continuous (S.valid hx e) k ξ (S.value_cont hx)
    (Weak.flat_cont (S.slope_cont hx) S.l a.w) (Weak.flat_cont (S.flux_cont hx) S.l a.w)

theorem decay_int (hx : S.In x) (e : S.P.FollowsLength x) (k : F.Good) (ξ t : ℝ) :
    Integrable (S.P.decay x F ξ t) (endMeasure 1) :=
  (Weak.local_cont (S.decay_cont hx e k ξ)).slice t

end Gauge.Strip
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.decay_cont
