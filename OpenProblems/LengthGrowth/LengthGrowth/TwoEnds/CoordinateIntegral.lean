import LengthGrowth.TwoEnds.SignedReading

/-! # Oriented integral substitution and testing in both charts -/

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

namespace Grid
variable {ξ ε z : ℝ}

namespace Panel
variable (P : Panel) (F : Frame)

theorem substitution (h : P.Good) (k : F.Good) (c : Continuous v) (t s : ℝ) :
    (∫ z in P.Z F t 0..P.Z F t s, v z) =
      ∫ y in (0:ℝ)..s, v (P.Z F t y) * P.Zu F t y :=
  (intervalIntegral.integral_comp_mul_deriv (f := P.Z F t) (f' := P.Zu F t)
    (fun y _ => P.z_space F t y)
    (((h.space_cont P F k).2.1.uncurry_left t).continuousOn) c).symm

end Panel
end Grid

open Grid
namespace System
variable (D : System a n R l m η C B)
variable {f g : ℝ → ℝ} {z : ℝ}

theorem Evolution.integral (e : D.Evolution x) (t : ℝ) (c : Continuous v)
    (j : ∀ s ∈ Icc (0:ℝ) 1,
      v ((D.right.P.panel x).Z (D.frame x) t s) * (D.right.P.panel x).Zu (D.frame x) t s = f s ∧
      v ((D.left.P.panel x).Z (D.frame x) t s) * (D.left.P.panel x).Zu (D.frame x) t s = -g s) :
    (∫ s in Ioc (0:ℝ) 1, f s) + (∫ s in Ioc (0:ℝ) 1, g s) = ∫ z in Ioc (0:ℝ) 1, v z := by
  have a := Panel.substitution _ _ (e.charts D).1 (e.good D) c t 1
  have b := Panel.substitution _ _ (e.charts D).2 (e.good D) c t 1
  obtain ⟨u,w,_⟩ := D.center_grid x t
  obtain ⟨p,q,_⟩ := e.outer D t
  rw [u,p,intervalIntegral.integral_congr (a := (0:ℝ)) (b := 1) (g := f)
    (by rw [uIcc_of_le zero_le_one]; exact fun s hs => (j s hs).1)] at a
  rw [w,q,intervalIntegral.integral_congr (a := (0:ℝ)) (b := 1) (g := fun s => -g s)
    (by rw [uIcc_of_le zero_le_one]; exact fun s hs => (j s hs).2),
    intervalIntegral.integral_neg,intervalIntegral.integral_symm] at b
  rw [← intervalIntegral.integral_of_le zero_le_one,← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one,← a,← neg_injective b,add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)

theorem Evolution.read_integral (e : D.Evolution x) (t : ℝ) (c : Continuous v)
    (k : D.Reads x t v f g) :
    (∫ s in Ioc (0:ℝ) 1, f s * (D.right.P.panel x).Zu (D.frame x) t s) +
      (∫ s in Ioc (0:ℝ) 1, -(g s * (D.left.P.panel x).Zu (D.frame x) t s)) =
        ∫ z in Ioc (0:ℝ) 1, v z := by
  apply e.integral D t c
  intro s hs
  rw [(k s hs.1).1,(k s hs.1).2,neg_neg]
  exact ⟨rfl,rfl⟩

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.integral
