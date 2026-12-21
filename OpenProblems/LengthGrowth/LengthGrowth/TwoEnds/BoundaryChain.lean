import LengthGrowth.TwoEnds.InteriorFlux

/-! # The derivative of the full boundary expression at a fixed time -/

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

def field (P : Panel) (F : Frame) (ξ t : ℝ) (H D : ℝ → ℝ) (u : ℝ) :=
  P.variation F ξ t u * H u + P.weight F ξ t u * D u

theorem derivative (a : P.Good) (k : F.Good) (ξ : ℝ)
    (v : Tower 1 (P.J t) H U Q R W)
    (e : ∀ᵐ u ∂endMeasure 1, D u =
      Differential.generator (H u) (U u) (Q u) (W u) (G u) + P.Y t u * U u) :
    Link 1 (fun u => endTerm P F ξ t u (H u) (U u) (Q u) (R u))
      (fun u => field P F ξ t H D u - reduced P F ξ t u (H u) (U u) (G u)) := by
  have m := P.wave_ac F ξ t
  refine ⟨((a.transfer_ac P F k ξ t).mul v.zero.ac).add
    ((ac_const 1 _).mul (flux_ac (P.freq F ξ t) v m.1 m.2)),?_⟩
  filter_upwards [v.zero.rate,v.one.rate,v.two.rate,v.three.rate,e] with s j r b d h
  have y := flux_rule (P.freq F ξ t) j r b d (P.wave_rule F ξ t s) (P.pulse_rule F ξ t s)
  apply (((P.transfer_space F ξ t s).mul j).add (y.const_mul (P.factor F t))).congr_deriv
  rw [field,h,add_assoc,change P F ξ t s _ _ _ _ _ a.unit,add_sub_assoc]

theorem integrate {U V Y : ℝ → ℝ} (h : Link 1 U (fun s => V s - Y s))
    (k : Integrable Y (endMeasure 1)) :
    (∫ s in Ioc (0:ℝ) 1, V s) =
      (∫ s in Ioc (0:ℝ) 1, Y s) + (U 1 - U 0) := by
  rw [← h.integral zero_le_one,← integral_add k (h.integrable zero_le_one)]
  apply integral_congr_ae
  filter_upwards with s
  abel

theorem integrate_field (a : P.Good) (k : F.Good) (ξ : ℝ)
    (v : Tower 1 (P.J t) H U Q R W)
    (e : ∀ᵐ u ∂endMeasure 1, D u =
      Differential.generator (H u) (U u) (Q u) (W u) (G u) + P.Y t u * U u)
    (i : Integrable (fun s => reduced P F ξ t s (H s) (U s) (G s)) (endMeasure 1)) :
    (∫ s in Ioc (0:ℝ) 1, field P F ξ t H D s) =
      (∫ s in Ioc (0:ℝ) 1, reduced P F ξ t s (H s) (U s) (G s)) +
        (endTerm P F ξ t 1 (H 1) (U 1) (Q 1) (R 1) -
          endTerm P F ξ t 0 (H 0) (U 0) (Q 0) (R 0)) :=
  integrate (derivative a k ξ v e) i

end Green
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Green.integrate_field
