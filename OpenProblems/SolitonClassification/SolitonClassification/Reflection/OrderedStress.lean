import SolitonClassification.Reflection.UniformStress

/-! # The two endpoint stress values cannot recur in the opposite order -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Sequence
variable {a : ℝ} {P : ℕ → Journey} (b : Sequence a P)
include b

theorem ordered_phase :
    ∀ᶠ j in atTop, ∀ x y : ℝ, 0≤x → x≤y → y≤1 →
      (P j).arc.w x=(P j).arc.w 1 → (P j).arc.w y≠(P j).arc.w 0 := by
  have i : a^2<1 := pow_lt_one₀ b.ratio.1.le b.ratio.2 (by decide)
  filter_upwards [b.close_w (show 0<(1-a^2)/4 by linarith)] with j e x y m n l p q
  have x1 : x∈Icc (0:ℝ) 1 := ⟨m,n.trans l⟩
  have y1 : y∈Icc (0:ℝ) 1 := ⟨m.trans n,l⟩
  have r := baseline_anti b.ratio x1 y1 n
  have k := (abs_lt.mp (e x x1)).1
  have z := (abs_lt.mp (e y y1)).2
  have t := (abs_lt.mp (e 1 (right_mem_Icc.mpr zero_le_one))).2
  rw [baseline_one b.ratio] at t
  rw [(P j).w_zero] at q
  linarith

theorem ordered :
    ∀ᶠ j in atTop, OrderedValues ((P j).arc.w ∘ (P j).parameter) (P j).length := by
  filter_upwards [b.ordered_phase] with j u x y i l k
  have c : (P j).parameter ((P j).length/2)=1 := by
    rw [←(P j).clock_one,Journey.parameter,(P j).clock.symm_apply_apply]
  simp only [Function.comp_apply,c,(P j).parameter_zero]
  apply u
  · simpa only [(P j).parameter_zero] using (P j).parameter.monotone i
  · exact (P j).parameter.monotone l
  simpa only [c] using (P j).parameter.monotone k

end Sequence

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Sequence.ordered
