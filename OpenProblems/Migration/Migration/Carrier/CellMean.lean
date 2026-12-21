import Migration.Carrier.OscillationAverage

/-! # Weak convergence of fast periodic coefficients and the carrier energy density -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Repeat
variable {w f g : ℝ → ℝ} {n i : ℕ} {m B ε a b : ℝ}

def mean (w : ℝ → ℝ) := prim w (2*π)/(2*π)
def oscillation (w : ℝ → ℝ) (s : ℝ) := w s - mean w

theorem centered (c : Continuous w) : prim (oscillation w) (2*π) = 0 := by
  unfold prim oscillation
  rw [intervalIntegral.integral_sub (c.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mean,mul_div_cancel₀ _ period_pos.ne']
  exact sub_self _

theorem averaging (q : Function.Periodic w (2*π)) (c : Continuous w) (d : Continuous f) :
    Tendsto (fun n : ℕ => ∫ x in (0:ℝ)..2*π, w ((n:ℝ)*x) * f x) atTop
      (𝓝 (mean w * prim f (2*π))) := by
  have p : Function.Periodic (oscillation w) (2*π) := fun s => by rw [oscillation,oscillation,q s]
  have v := zero_mean p (centered c) (c.sub continuous_const) d
  have y := v.add (tendsto_const_nhds (x := mean w * prim f (2*π)))
  rw [zero_add] at y
  apply y.congr'
  apply Eventually.of_forall
  intro n
  simp only [oscillation,sub_mul,prim]
  rw [intervalIntegral.integral_sub (f := fun x => w ((n:ℝ)*x) * f x)
    (g := fun x => mean w * f x)
    (((c.comp (continuous_const.mul continuous_id)).mul d).intervalIntegrable _ _)
    ((continuous_const.mul d).intervalIntegrable _ _),intervalIntegral.integral_const_mul,sub_add_cancel]

theorem square_mean : mean (fun s => k s^2) = 2*stress*drift := by
  unfold mean prim drift
  rw [Jet.square_integral]
  ring

theorem carrier_average (d : Continuous f) :
    Tendsto (fun n : ℕ => ∫ x in (0:ℝ)..2*π, k ((n:ℝ)*x)^2 * f x) atTop
      (𝓝 (2*stress*drift * prim f (2*π))) := by
  rw [← square_mean]
  exact averaging (fun s => by simp only [k_period s]) (k_cont.pow 2) d

end Repeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Repeat.averaging
#print axioms MigrationGeometry.Carrier.Repeat.carrier_average
