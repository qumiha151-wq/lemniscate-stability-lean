import LengthGrowth.TwoEnds.OutwardInverse

/-! # Joining continuous scalar fields on a moving two-sided interval -/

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

variable {f g : ℝ → ℝ → ℝ} {z : ℝ}

def point (x : Sources) (t z : ℝ) := (D.frame x).width t * z - (D.frame x).offset t

def pull (x : Sources) (f g : ℝ → ℝ → ℝ) (t z : ℝ) :=
  if 0 ≤ D.point x t z then f t ((D.right.P.panel x).inverse t (D.point x t z))
  else g t ((D.left.P.panel x).inverse t (-D.point x t z))

def glue (x : Sources) (f g : ℝ → ℝ → ℝ) (t z : ℝ) := D.pull x f g (max t 0) z

theorem Evolution.point_cont (e : D.Evolution x) :
    Continuous (Function.uncurry (D.point x)) :=
  (((e.good D).size.c.comp continuous_fst).mul continuous_snd).sub
    ((e.good D).shift.c.comp continuous_fst)

theorem Evolution.charts (e : D.Evolution x) :
    (D.right.P.panel x).Good ∧ (D.left.P.panel x).Good :=
  ⟨D.right.valid e.coupled.fixed.1 e.rate_plus,D.left.valid e.coupled.fixed.1 e.rate_minus⟩

theorem Evolution.glue_cont (e : D.Evolution x) (h : Continuous (Function.uncurry f))
    (k : Continuous (Function.uncurry g)) (j : ∀ t, 0 ≤ t → f t 0 = g t 0) :
    Continuous (Function.uncurry (D.glue x f g)) := by
  obtain ⟨p,q⟩ := e.charts D
  let T := fun y : ℝ × ℝ => max y.1 0
  have c : Continuous T := continuous_fst.max continuous_const
  have v : Continuous (fun y : ℝ × ℝ => D.point x (T y) y.2) :=
    (e.point_cont D).comp (c.prodMk continuous_snd)
  have a₁ := h.comp (c.prodMk ((p.inverse_cont _).comp (c.prodMk v)))
  have b := k.comp (c.prodMk ((q.inverse_cont _).comp (c.prodMk v.neg)))
  refine a₁.if_le b (continuous_const (y := (0:ℝ))) v ?_
  intro y hy
  have r (S : Gauge.Strip a η C) (h : (S.P.panel x).Good) :
      (S.P.panel x).inverse (T y) 0 = 0 := by
    have z := h.back _ (T y) 0
    rwa [(S.P.panel_ends x (T y)).1] at z
  change f (T y) ((D.right.P.panel x).inverse (T y) (D.point x (T y) y.2)) =
    g (T y) ((D.left.P.panel x).inverse (T y) (-D.point x (T y) y.2))
  rw [← hy,neg_zero,r D.right p,r D.left q]
  exact j _ (le_max_right _ _)

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.glue_cont
