import LengthGrowth.TwoEnds.PredictedRates

/-! # Continuous endpoint speeds, including the right derivative at time zero -/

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


theorem velocity_integral {p : Speed} (e : velocity η p =ᵐ[half] u) (ht : 0 ≤ t) :
    Motion.position η p t = ∫ s in (0:ℝ)..t, u s := by
  rw [position,max_eq_left ht]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht]
  exact ae_mono (Measure.restrict_mono (fun _ h => h.1) le_rfl) e

theorem at_start {p : Speed} (e : velocity η p =ᵐ[half] u) (c : Continuous u)
    (ht : 0 ≤ t) : HasDerivWithinAt (Motion.position η p) (u t) (Ici 0) t :=
  (read_ftc c t).hasDerivWithinAt.congr (fun _ hs => velocity_integral e hs) (velocity_integral e ht)

open Gauge
namespace System
variable (D : System a n R l m η C B)

theorem offsets_within (hx : ‖x‖ ≤ radius R) (e : D.rates x = x.2) (ht : 0 ≤ t) :
    HasDerivWithinAt (D.U.offsets x) (D.velocityPair x t) (Ici 0) t := by
  have g := D.velocity_ae hx e
  have p := D.predicted_cont hx
  exact (at_start (η := η) (p := (D.U.S x).2.1) (g.mono fun _ j => congrArg Prod.fst j)
    p.fst ht).prodMk (at_start (η := η) (p := (D.U.S x).2.2)
      (g.mono fun _ j => congrArg Prod.snd j) p.snd ht)

theorem offsets_deriv (hx : ‖x‖ ≤ radius R) (e : D.rates x = x.2) (ht : 0 < t) :
    HasDerivAt (D.U.offsets x) (D.velocityPair x t) t :=
  (D.offsets_within hx e ht.le).hasDerivAt (Ici_mem_nhds ht)

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.offsets_within
#print axioms LengthGrowth.TwoEnds.Motion.System.offsets_deriv
