import SolitonClassification.Gap.DriftEquations

/-! # The universal limiting vector field in angular time -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

namespace Regime
variable {s : ℕ → Support} (a : Regime s)
include a

theorem slope {t v m u F : ℕ → ℝ} {L : ℝ}
    (p : ∀ n, |v n-m n|≤3*(s n).err (t n)*(s n).height (t n)^2)
    (q : ∀ n, |u n|≤|(s n).p.b|) (f : Tendsto F atTop (𝓝 L))
    (e : ∀ n, (s n).ν*v n/(s n).Y (t n) = F n+(s n).ν*(u n*γ)/(s n).Y (t n)+
      (s n).ν*(v n-m n)/(s n).Y (t n)) :
    Tendsto (fun n => (s n).ν*v n/(s n).vU (t n)) atTop (𝓝 L) := by
  have h := a.quotient (u := fun n => (s n).ν*(v n-m n)) (B := 480*ceiling)
    (t := t) (fun n => (a.directed n).rate_bound (p n))
  have k := ((f.add (a.force q t)).add h).div (a.angular t) one_ne_zero
  rw [add_zero,add_zero,div_one] at k
  apply k.congr
  intro n
  simp only [Pi.div_apply,←e n]
  rw [div_div_div_cancel_right₀ ((a.directed n).y_ne _)]

theorem dy {t : ℕ → ℝ} {X : ℝ} (h : Tendsto (fun n => (s n).aX (t n)) atTop (𝓝 X)) :
    Tendsto (fun n => (s n).fY (t n)) atTop (𝓝 (driftY X)) := by
  exact a.slope (t := t) (v := fun n => (s n).vy (t n)) (u := fun n => (s n).p.b)
    (m := fun n => meanY (s n).p.b ((s n).X (t n)) ((s n).Y (t n)))
    (fun n => (a.directed n).vy _) (fun _ => le_rfl)
    ((h.const_mul 2).div_const 3) (fun n => (a.directed n).drift_eqY _)

end Regime

namespace Aligned
variable {s : ℕ → Support} {k : ℝ} (a : Aligned s k)
include a

theorem dx {t : ℕ → ℝ} {Y : ℝ} (h : Tendsto (fun n => (s n).aY (t n)) atTop (𝓝 Y)) :
    Tendsto (fun n => (s n).fX (t n)) atTop (𝓝 (driftX k Y)) := by
  exact a.slope (t := t) (v := fun n => (s n).vx (t n)) (u := fun n => (s n).p.a-1)
    (m := fun n => meanX (s n).p.a ((s n).X (t n)) ((s n).Y (t n)))
    (fun n => (a.directed n).vx _) (fun n => Physical.defect _)
    (((a.quotient_mass t).sub (h.const_mul 2)).div_const 3)
    (fun n => (a.directed n).drift_eqX _)

end Aligned

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Aligned.dx
#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.dy
