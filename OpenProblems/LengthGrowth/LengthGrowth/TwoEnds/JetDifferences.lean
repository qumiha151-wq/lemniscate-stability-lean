import LengthGrowth.TwoEnds.JetMultiplier

/-! # Each multiplier times its row has a vanishing Lipschitz constant -/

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


open Chart
namespace Gauge

variable {F G : Surface a η C} {U V : Budget a η C}

namespace Strip
variable (S : Strip a η C)

theorem wt_pos : 0 < Gauge.weight S := mul_pos S.pos (S.amp_pos 0)

theorem wt_ratio (x y : Sources) :
    Gauge.weight S * S.ratio x y = S.R * (sqrt S.R * ‖x-y‖) := by
  rw [Gauge.weight,mul_assoc,S.scale]

theorem row_bound (x : Sources) (i : Fin 5) :
    ‖(S.P.space x).1 i‖ ≤ C * sqrt S.R * ‖x‖ :=
  (norm_le_pi_norm _ i).trans ((norm_fst_le _).trans (S.P.space_le x))

theorem row_diff (x y : Sources) (i : Fin 5) :
    ‖(S.P.space x).1 i - (S.P.space y).1 i‖ ≤ C * sqrt S.R * ‖x-y‖ := by
  simpa only [map_sub,Prod.fst_sub,Pi.sub_apply] using S.row_bound (x-y) i

theorem piece_estimate {i : Fin 5} (hx : S.In x) (hy : S.In y) (p : 0 < A)
    (e : ∀ t s, Pair (S.ratio x y) (A * Gauge.weight S)
      (S.P.capped i x t s) (S.P.capped i y t s)) :
    ‖S.P.piece i x - S.P.piece i y‖ ≤ (2*A*C) * S.R^2 * radius S.R * ‖x-y‖ := by
  have c := zero_le_one.trans S.cost
  have g := mul_nonneg p.le S.wt_pos.le
  have w := mul_nonneg g (S.nonneg x y)
  refine (act_difference (S.cap_cont i hx) (S.cap_cont i hy) (S.nonneg _ _) e _ _).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (S.row_diff x y i) g)
      (mul_le_mul_of_nonneg_left ((S.row_bound y i).trans
        (mul_le_mul_of_nonneg_left hy (by positivity))) w)).trans_eq ?_)
  rw [mul_assoc A (Gauge.weight S) (S.ratio x y),S.wt_ratio,Gauge.weight,sizeAt]
  linear_combination 2*A*C*S.R*radius S.R*‖x-y‖ * Real.sq_sqrt S.pos.le

end Strip

theorem piece_bound (h : Matching.Front a) (k : 0 < η) (c : 1 ≤ C) (i : Fin 5) :
    ∃ B : ℝ, 0 < B ∧ ∀ (S : Strip a η C) x y, S.In x → S.In y →
      ‖S.P.piece i x - S.P.piece i y‖ ≤ B * S.R^2 * radius S.R * ‖x-y‖ := by
  obtain ⟨A,p,j⟩ := caps h k c i
  have u := zero_lt_one.trans_le c
  exact ⟨2*A*C,by positivity,fun S x y hx hy => S.piece_estimate hx hy p (j S x y hx hy)⟩

end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.piece_bound
