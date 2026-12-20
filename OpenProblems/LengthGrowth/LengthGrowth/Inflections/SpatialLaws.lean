import LengthGrowth.Inflections.ShiftedCopies
import LengthGrowth.Winding.Signal

/-! # Combining the physical weak limit and the finer position observables -/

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


def SpatialLaws (b : ℝ) (X Y V : ℝ → ℝ → ℝ) : Prop :=
  let r := fun t => loopScale (t+b)
  let z := Winding.position X Y
  CircularLimit z V ∧
  ∃ L : ℝ → ℝ, Tendsto L atTop atTop ∧
    (∀ t, 0 ≤ t → planeLength (X t) (Y t) = 4*r t*L t) ∧
    Distribution r L z V ∧ Oscillation r z ∧ Signal r L z V

include e h

theorem shifted_effects (hb : 0 ≤ b) :
    Distribution (fun t => loopScale (t+b)) (l ∘ phase b) (traced b l W Z)
      (restart b (relSpeed (physSpeed l) Z)) ∧
    Oscillation (fun t => loopScale (t+b)) (traced b l W Z) ∧
    Signal (fun t => loopScale (t+b)) (l ∘ phase b) (traced b l W Z)
      (restart b (relSpeed (physSpeed l) Z)) := by
  have f := shifted_family e h hb
  have c : ContinuousOn (phase b) (Ici (0:ℝ)) := by
    have j : Continuous (fun t : ℝ => Real.exp 2 + 2*(t+b)) := by fun_prop
    exact (j.continuousOn.log (fun t ht => by
      have i : 0 ≤ t := ht
      positivity)).div_const _
  have v (t) (ht : 0 ≤ t) : Horizontal (loopScale (t+b))
      (Winding.segment l W (phase b t)) (traced b l W Z t) :=
    (e.copies (loopClock_pos (add_nonneg ht hb))).horizontal
      (labels_change h (add_nonneg ht hb)) (loopScale_pos (t+b))
  have o := f.oscillation e.initial (e.flow.length.comp_continuousOn c) v
  exact ⟨f.distribution,o,f.signal v o⟩

theorem spatial_laws {θ K P S : ℝ → ℝ → ℝ} (hb : 0 ≤ b)
    (hf : FreeLoop (relabel (physX l W) Z) (relabel (physY l W) Z)
      θ K P S (relSpeed (physSpeed l) Z))
    (hs : ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      ContDiffAt ℝ ∞ (Function.uncurry (restart b (relabel (physX l W) Z))) p ∧
      ContDiffAt ℝ ∞ (Function.uncurry (restart b (relabel (physY l W) Z))) p) :
    SpatialLaws b (restart b (relabel (physX l W) Z))
      (restart b (relabel (physY l W) Z)) (restart b (relSpeed (physSpeed l) Z)) := by
  have d := shifted_effects e h hb
  rw [← restart_position] at d
  refine ⟨physical_measure hb (later hb hf) hs d.1,l ∘ phase b,(shifted_family e h hb).long,
    ?_,d⟩
  intro t ht
  exact (h.length hf (add_nonneg ht hb)).trans (mul_assoc _ _ _).symm

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.shifted_effects
#print axioms LengthGrowth.Inflections.spatial_laws
