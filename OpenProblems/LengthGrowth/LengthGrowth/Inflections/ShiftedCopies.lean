import LengthGrowth.Inflections.PhysicalMeasure

/-! # Circular and oscillatory observables after any nonnegative restart -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open LengthGrowth.Winding

variable {a : Profile} {C R B η : ℝ} {l : ℝ → ℝ}
variable {W : LoopData} {Q : ℝ → ℝ → ℝ}

variable {Z : ℝ → ℝ → ℝ}
variable (e : Evolution a C R B η l W Q) (h : Labels Z)
variable {b : ℝ}


def phase (b t : ℝ) := loopClock (t+b)

def traced (b : ℝ) (l : ℝ → ℝ) (W : LoopData) (Z : ℝ → ℝ → ℝ) (t u : ℝ) :=
  (loopScale (t+b):ℂ) * whole l W (phase b t) (Z (t+b) u)

theorem restart_position :
    Winding.position (restart b (relabel (physX l W) Z))
      (restart b (relabel (physY l W) Z)) = traced b l W Z := by
  funext t u
  unfold Winding.position restart relabel physX physY traced whole phase
  unfold Winding.position
  push_cast
  ring

include e h

theorem shifted_family (hb : 0 ≤ b) :
    Family a.k (body a) C (fun t => loopScale (t+b)) (l ∘ phase b)
      (fun t => B * Real.exp (-η * phase b t)) (traced b l W Z)
      (fun t => Winding.segment l W (phase b t)) (fun t => Winding.tangent l W (phase b t))
      (fun t => W (phase b t) 0) (restart b (relSpeed (physSpeed l) Z)) := by
  have g : Tendsto (phase b) atTop atTop :=
    loopClock_top.comp (tendsto_atTop_add_const_right _ b tendsto_id)
  have p (t) (ht : 0 ≤ t) : 0 < phase b t := loopClock_pos (add_nonneg ht hb)
  obtain ⟨i,j,k⟩ := e.limits
  refine ⟨e.profile_end,cont_k a,excursion e.initial,fun t ht => e.approximate (p t ht).le,
    ?_,?_,i.comp g,j.comp g,k.comp g⟩
  · intro t ht
    exact (e.copies (p t ht)).label_image (labels_change h (add_nonneg ht hb)) (loopScale_pos _)
  intro t ht f hf
  have v : 0 < physSpeed l (t+b) :=
    mul_pos (loopScale_pos _) (zero_lt_one.trans_le (e.flow.lower _))
  exact (e.copies (p t ht)).label_mean
    (labels_change h (add_nonneg ht hb)) (loopScale_pos _) v hf

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.restart_position
#print axioms LengthGrowth.Inflections.shifted_family
