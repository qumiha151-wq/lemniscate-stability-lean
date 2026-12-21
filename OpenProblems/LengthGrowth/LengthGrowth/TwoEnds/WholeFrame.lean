import LengthGrowth.TwoEnds.RescaledChart

/-! # One common moving interval for both oriented coordinate changes -/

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

open Grid

theorem valid (hx : S.In x) (e : S.P.FollowsLength x) : (S.P.panel x).Good := by
  have m := (Gauge.predicted S.front S.weight S.cost).cont S x hx
  change Continuous (fun z : ℝ × ℝ => S.P.predicted x z.1) at m
  have m₀ := m.comp (continuous_id' (X := ℝ) |>.prodMk (continuous_const (y := (0:ℝ))))
  have d : Continuous (S.P.predicted x) := m₀
  exact ⟨⟨S.len_cont,continuous_const,fun _ ht => length_deriv _ _ ht⟩,
    ⟨S.P.move_cont S.weight x,d,fun t ht => (e t ht.le).hasDerivAt (Ici_mem_nhds ht)⟩,
    S.P.unit,fun t => ⟨S.length t,S.move hx t⟩⟩

theorem arm_rate (hx : S.In x) (e : S.P.FollowsLength x) :
    Rate (S.P.armLength x) (S.P.armSpeed x) := by
  have r := S.valid hx e
  exact ⟨r.stretch.c.add r.slide.c,r.stretch.r.add r.slide.r,
    fun t ht => (r.stretch.d t ht).add (r.slide.d t ht)⟩

end Strip
end Gauge

open Gauge Grid
namespace System
variable (D : System a n R l m η C B)

def frame (x : Sources) : Frame where
  offset := D.left.P.armLength x
  width := D.right.P.armLength x + D.left.P.armLength x
  left := D.left.P.armSpeed x
  total := D.right.P.armSpeed x + D.left.P.armSpeed x

theorem frame_span (x : Sources) (t : ℝ) :
    (D.frame x).offset t = (D.span x t).2 ∧
    (D.frame x).width t = (D.span x t).1 + (D.span x t).2 := ⟨rfl,rfl⟩

theorem Evolution.good (e : D.Evolution x) : (D.frame x).Good := by
  have p := D.right.arm_rate e.coupled.fixed.1 e.rate_plus
  have q := D.left.arm_rate e.coupled.fixed.1 e.rate_minus
  exact ⟨q,⟨p.c.add q.c,p.r.add q.r,fun t ht => (p.d t ht).add (q.d t ht)⟩,
    fun t => add_pos (e.coupled.positive t).1 (e.coupled.positive t).2⟩

theorem Evolution.ends (e : D.Evolution x) (ht : 0 ≤ t) :
    (D.frame x).left t = -D.left.P.full x t (D.left.len t) ∧
    (D.frame x).total t =
      -D.right.P.full x t (D.right.len t) - D.left.P.full x t (D.left.len t) := by
  have h (S : Strip a η C) (k : S.In x) : S.P.armSpeed x t = -S.P.full x t (S.len t) := by
    rw [Wing.armSpeed,S.P.predicted_eq S.front S.initial x ht (S.move k t),add_sub_cancel]
    rfl
  have q := h D.left e.coupled.fixed.1
  refine ⟨q,?_⟩
  change D.right.P.armSpeed x t + D.left.P.armSpeed x t = _
  rw [h D.right e.coupled.fixed.1,q,sub_eq_add_neg]

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.good
#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.ends
