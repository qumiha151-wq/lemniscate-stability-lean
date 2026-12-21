import LengthGrowth.TwoEnds.PulseLaw

/-! # Exact beta value for the actual continuous control trace -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Join Corrector
open Real
open LengthGrowth.Inflections
namespace Closing

variable {a : Profile} {m l R D C : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

variable {w η A B M N : ℝ} {ψ φ : ℝ → ℝ}

variable {P : Loads → PairFields → Prop}

variable {S : Loads →L[ℝ] PairFields}
variable (p : Side a l D) (q : Side a m D)

variable (W : Pulses l M N a.w η)

variable {i : ℕ} {t x : ℝ} {z : Targets}

namespace PulseRows
variable {p : Side a l D} {W : Pulses l M N a.w η} {kη : η < 1/8}
variable (V : PulseRows p W kη)
variable (Q : Rates p W)

theorem reading (hl : 1 ≤ l) (d : 0 ≤ D) (z : Targets) :
    p.diff.B (V.low z 0 0) = z := by
  let v := startFn l a.w p.offset W.first W.second (0 : LowJet) z
  have e : re (V.low z 0 0) =ᵐ[half] v := by
    filter_upwards [V.slice z 0 le_rfl 0,Lp.coeFn_zero ℂ 2 half] with x h j
    unfold v startFn
    change (V.path z 0 0 x).re = ((0 : H) x).re + _ + _
    rw [h,j]
    simp [castWave,wave,Join.modeJet,fastSpace,spaceTerm]
  have i : observables l (weight l (truncated a l)) v = z := by
    have b := measured_start p W hl d 0 z
    rw [Pi.zero_apply,map_zero,zero_add] at b
    exact b
  have h : ∀ᵐ x ∂volume, x ∈ uIoc 0 l → re (V.low z 0 0) x = v x := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp e] with x hx r
    rw [uIoc_of_le (by linarith : 0 ≤ l)] at r
    exact hx r.1
  rw [p.diff.formula,value]
  refine Eq.trans ?_ i
  exact Prod.ext (intervalIntegral.integral_congr_ae h)
    (intervalIntegral.integral_congr_ae (h.mono fun _ hx r => congrArg (_ * ·) (hx r)))

end PulseRows
end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.PulseRows.reading
