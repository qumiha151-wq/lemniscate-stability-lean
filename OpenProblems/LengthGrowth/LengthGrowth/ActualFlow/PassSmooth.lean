import LengthGrowth.ActualFlow.ReadTime
import LengthGrowth.ActualFlow.ScaleIntegral

/-! Smooth corrections on positive time. Extension by the primitive
gives a differentiable correction across the initial time without
requiring any derivative of the supplied function there. -/

noncomputable section
open MeasureTheory Filter
namespace LengthGrowth.RotatingFront.Rows.Join

variable {u q U V : ℝ → ℝ → ℝ}

theorem unweighted.add_smooth {R ω : ℝ} (h : unweighted R ω u q)
    (hr : 1 ≤ R) (hw : 0 ≤ ω)
    (hU : Continuous (Function.uncurry U)) (hV : Continuous (Function.uncurry V))
    (hd : ∀ t : ℝ, 0 < t → ∀ z : ℝ, HasDerivAt (fun r => U r z) (V t z) t) :
    unweighted R ω (u+U) (q+V) := by
  let P (t z : ℝ) := U 0 z + ∫ r in (0:ℝ)..t, V r z
  have hp : Continuous (Function.uncurry P) := by
    have hW : Continuous (Function.uncurry (fun z r => V r z)) := hV.comp continuous_swap
    exact ((hU.uncurry_left 0).comp continuous_snd).add
      ((moving_integral hW).comp continuous_swap)
  have dp (t z : ℝ) : HasDerivAt (fun r => P r z) (V t z) t := by
    have c := hV.uncurry_right z
    exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt).const_add (U 0 z)
  have same (t : ℝ) (ht : 0 < t) (z : ℝ) : P t z = U t z := by
    unfold P
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun r => U r z)
      (f' := fun r => V r z) ht.le (hU.uncurry_right z).continuousOn
      (fun r h => hd r h.1 z) ((hV.uncurry_right z).intervalIntegrable 0 t),
      add_sub_cancel]
  have k : unweighted R ω P V := read_smooth hr hw hp hV dp
  apply h.add_ae k
  filter_upwards [half_pos] with t ht
  exact Eventually.of_forall fun z => ⟨congrArg (u t z + ·) (same t ht z).symm,rfl⟩

theorem pass_smooth (h : unweighted 1 0 u q)
    (hU : Continuous (Function.uncurry U)) (hV : Continuous (Function.uncurry V))
    (hd : ∀ t : ℝ, 0 < t → ∀ z : ℝ, HasDerivAt (fun r => U r z) (V t z) t) :
    unweighted 1 0 (u+U) (q+V) :=
  h.add_smooth le_rfl le_rfl hU hV hd

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.unweighted.add_smooth
#print axioms LengthGrowth.RotatingFront.Rows.Join.pass_smooth
