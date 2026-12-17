import LengthGrowth.Winding.Physical
import LengthGrowth.Winding.Signal
import LengthGrowth.ActualFlow.SmoothOutcome

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open MeasureTheory

open Asymptotics

/-- A zero-turning solution with logarithmic excess length.
Its diameter has a limit at the dilation scale, yet its horizontal extent
has separated recurrent ranges. The length measure has a uniform circular
limit, a positive sharp radial discrepancy and a periodic next term.
One explicit exterior test detects the oscillation in this next term. -/
theorem winding_flow :
    ∃ (X Y θ K P S V : ℝ → ℝ → ℝ) (l : ℝ → ℝ) (ω₀ : ℝ),
      FreeLoop X Y θ K P S V ∧
      (∀ p : ℝ × ℝ, 0 ≤ p.1 →
        ContDiffAt ℝ ∞ (Function.uncurry X) p ∧ ContDiffAt ℝ ∞ (Function.uncurry Y) p) ∧
      (115035/10^6 < ω₀ ∧ ω₀ < 115036/10^6) ∧
      (∀ t, 0 ≤ t → planeLength (X t) (Y t) = 4 * scale t * l t) ∧
      (∃ b : ℝ, Tendsto (fun t => l t - ω₀ * clock t) atTop (𝓝 b)) ∧
      Tendsto l atTop atTop ∧
      Tendsto (fun t : ℝ => planeLength (X t) (Y t) /
        (t^((1:ℝ)/4) * Real.log t)) atTop (𝓝 (2 * (2:ℝ)^((1:ℝ)/4) * ω₀)) ∧
      Tendsto (fun t : ℝ => planeLength (X t) (Y t) / t^((1:ℝ)/4)) atTop atTop ∧
      ¬ ((fun t => planeLength (X t) (Y t)) =O[atTop] (fun t : ℝ => t^((1:ℝ)/4))) ∧
      Distribution scale l (position X Y) V ∧ Oscillation scale (position X Y) ∧
      Signal scale l (position X Y) V := by
  obtain ⟨a,C,R,B,η,l,W,Q,h⟩ := evolution_exists
  have hs := h.flow
  obtain ⟨Z,hz,hl⟩ := hs.labels_exist
  have hf := hs.pure_flow hz hl
  let X := relabel (physX l W) (pureZ Z)
  let Y := relabel (physY l W) (pureZ Z)
  let c := 2 * (2:ℝ)^((1:ℝ)/4) * a.w
  have hw := h.positive
  have hp : 0 < c := by unfold c; positivity
  have he : Tendsto (fun t : ℝ => planeLength (X t) (Y t) /
      (t^((1:ℝ)/4) * Real.log t)) atTop (𝓝 c) := by
    refine hs.physical_limit.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    unfold X Y
    rw [hl.length hf ht,hs.physical.length ht]
  have hj := hf.joint_smooth (hs.futureX hz) (hs.futureY hz) (hs.futureSpeed hz)
  have he' := after_one_limit (X := X) (Y := Y) he
  have hd := growth_diverges
    (L := fun t => planeLength (afterOne X t) (afterOne Y t)) hp he'
  obtain ⟨b,hb⟩ := h.flow.intercept
  obtain ⟨hdist,hwidth⟩ := h.effects hl
  have signal := hwidth
  simp_rw [carried_eq] at signal
  have hsignal := (h.family hl).signal (fun t ht =>
    (h.copies (clock_pos ht)).horizontal
      (labels_change hl (add_nonneg ht zero_le_one)) (scale_pos t)) signal
  refine ⟨afterOne X,afterOne Y,_,_,_,_,_,stretch l,a.w,hf.after_one,
    fun p ht => ⟨after_one_smooth hj.1 p ht,after_one_smooth hj.2 p ht⟩,
    h.initial.freq,?_,⟨b,hb.comp clock_top⟩,h.limits.1.comp clock_top,
    he',hd,growth_not_bigO hd,hdist,hwidth,?sign⟩
  case sign =>
    change Signal scale (stretch l) (fun t => position (relabel (physX l W) (pureZ Z))
      (relabel (physY l W) (pureZ Z)) (t+1)) _
    simp_rw [carried_eq]
    exact hsignal
  intro t ht
  change planeLength (X (t+1)) (Y (t+1)) = _
  unfold X Y
  rw [hl.length hf (add_nonneg ht zero_le_one),physSpeed,← mul_assoc]
  rfl

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.winding_flow
