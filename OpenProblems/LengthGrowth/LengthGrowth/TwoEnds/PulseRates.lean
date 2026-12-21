import LengthGrowth.TwoEnds.PulseIsolation
import LengthGrowth.ActualFlow.ReadTop

/-! # Weighted time derivatives of the two controls -/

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

theorem rate_outside (hl : 1 ≤ l) (t x : ℝ) (hx : l+a.w*t ≤ x) :
    fastTime W.first l a.w t x = 0 ∧ timeTerm W.second l a.w t x = 0 := by
  have j : l+a.w*t-x < l/4 := by linarith
  have h := W.modes.mass.outside _ (.inl j)
  have k := W.modes.normalized.outside _ (.inl j)
  rw [fast_time _ W.modes.mass.smooth,timeTerm,
    (transported_time _ W.modes.normalized.smooth _ _ _ _).deriv,
    h.deriv_eq,k.deriv_eq,h.eq_of_nhds,k.eq_of_nhds]
  simp

def rateWave (z : Targets) (t x : ℝ) : ℂ :=
  ((exp (η*t) * modeTime l a.w p.offset W.first W.second z t x : ℝ) : ℂ)

theorem rate_cost {q : Forcing} {r : ℝ} (hl : 1 ≤ l) (hr : 0 ≤ r)
    (h : ‖q‖^2 ≤ 72*r^2/l) : ‖q‖ ≤ 9*r/sqrt l := by
  have a : 0 < l := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,Real.sq_sqrt a.le,mul_pow]
  exact h.trans (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg r]) a.le)

structure Rates where
  T : Targets →L[ℝ] Forcing
  bound : ‖T‖ ≤ 9 * height D M N / sqrt l
  reads : ∀ z, Reads (T z) (rateWave p W z)

theorem rates (hl : 1 ≤ l) (hw : 0 ≤ a.w) (b : 0 ≤ M) (c : 0 ≤ N) :
    Nonempty (Rates p W) := by
  obtain ⟨u,f,s⟩ := cost_lift hl hw (fast_time_cont l a.w W.modes.mass.smooth)
    (fun t _ x h => (rate_outside W hl t x h).1) W.modes.fast.temporal
  obtain ⟨v,g,r⟩ := cost_lift hl hw (time_cont l a.w W.modes.normalized.smooth)
    (fun t _ x h => (rate_outside W hl t x h).2) W.modes.slow.temporal
  refine ⟨columns p.offset u v,?_,columns_reads s r p.offset⟩
  have q := center_bound hl p.sensor.size p.sensor.circle
  have a₀ : 0 ≤ l := by linarith
  refine (columns_norm _ _ _).trans ((add_le_add (rate_cost hl b f) (mul_le_mul
    (show 1+|p.offset| ≤ 2+D by linarith)
    (rate_cost hl c (g.trans (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg N]) a₀)))
    (norm_nonneg _) (by linarith [abs_nonneg p.offset]))).trans_eq ?_)
  unfold height
  ring

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.rate_outside
#print axioms LengthGrowth.TwoEnds.Closing.rates
